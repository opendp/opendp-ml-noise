// Host-only differential driver for the Lean formalization (no GPU).
// Prints deterministic outputs of the native host kernels on pseudorandom
// inputs (fixed seed); tests/k2_diff.lean checks every line against Lean.
//
//   T k J n E                       k2_exponent + k2_pow2_neg (threshold of (k,J))
//   P abits clipbits p R IR invbits normalized_profile_new
//   C abits clipbits p mubits C     normalized_center (clamped center)
//   I abits clipbits p C k J neg I  normalized_resolve at full depth
//   L p C k J neg depth I           first resolving lazy depth and its index
//   U key[8] sample counter lo hi   chacha_grouped_unit
//   K leaf[8] key[8]                derive_sampler_schedule
//   D sigma clip p ok1 abits ok2 R invbits  profile derivation from sigma
//   Z p C k J neg d ok index         normalized_resolve at nibble depth d
//   Q p C k J neg packed depth index finalize_normalized depth sequence
//   S n ok k                         shell_from_run (terminated run n >= 8)
//   F abits p index ok bits         normalized_index_to_f32
//   G ma s index ok bits             normalized_index_to_f32, synthetic profile
//   A k J Vhi Vlo accept level      k2_accept_core on a finite bit tape
//   X k m n r48                     k2_exponent on raw (k, m), edge words
//   W r48 E                         k2_pow2_neg on edge fractions
//   R ma oe Rc t C st k raw tbits tcount tctr fst fbits fctr favail nu lo hi ...
//                                   one coordinate end to end on the entropy
//                                   stream: preload_first(unit 0), proposal_step
//                                   until accepted/failed, trace_pack, then
//                                   entropy_resume_from_tail + finalize_normalized;
//                                   the nu units the two halves fetched follow
//
// Build (from lean/):
//   clang++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off \
//     -I ../native/detail tests/native/diff.cpp -o build/k2_diff
#include <cinttypes>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <vector>

#include "sampler.h"
#include "normalized_lattice.h"

namespace {
uint64_t state = 0x6b32646966660001ull;
uint64_t next() {  // splitmix64
    uint64_t z = (state += 0x9e3779b97f4a7c15ull);
    z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9ull;
    z = (z ^ (z >> 27)) * 0x94d049bb133111ebull;
    return z ^ (z >> 31);
}
// A finite bit tape: count bits per call, most significant first.
struct BitTape {
    std::vector<int> bits;
    size_t pos = 0;
    void push(unsigned __int128 v, uint32_t w) { for (int i = (int)w - 1; i >= 0; --i) bits.push_back((int)((v >> i) & 1)); }
    uint64_t operator()(uint32_t count) {
        uint64_t r = 0;
        for (uint32_t i = 0; i < count; ++i) {
            if (pos >= bits.size()) { std::fprintf(stderr, "bit tape overrun\n"); std::exit(1); }
            r = (r << 1) | (uint64_t)bits[pos++];
        }
        return r;
    }
};
uint64_t f64_bits(double x) { uint64_t b; std::memcpy(&b, &x, 8); return b; }
uint32_t f32_bits(float x) { uint32_t b; std::memcpy(&b, &x, 4); return b; }
double f64_of(uint64_t b) { double x; std::memcpy(&x, &b, 8); return x; }
}  // namespace

int main() {
    // Thresholds: edge shells and cells, then pseudorandom ones.
    const uint64_t ks[] = {0, 1, 2, 3, 4, 5, 100, 185361, 185362};
    const uint64_t js[] = {0, 1, (1ull << 60) - 1, (1ull << 59), 12345};
    for (uint64_t k : ks)
        for (uint64_t j : js) {
            uint64_t n, r;
            rg::k2_exponent(k, j + 1, &n, &r);
            std::printf("T %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", k, j, n, rg::k2_pow2_neg(r));
        }
    for (int i = 0; i < 2000; ++i) {
        const uint64_t k = (i % 2) ? next() % 8 : next() % 185363;
        const uint64_t j = next() >> 4;
        uint64_t n, r;
        rg::k2_exponent(k, j + 1, &n, &r);
        std::printf("T %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", k, j, n, rg::k2_pow2_neg(r));
    }
    // Profile derivation from (sigma, clip, p): binary_multiplier_from_requested_scale
    // then normalized_profile_new (D sigmabits clipbits p ok1 abits ok2 R invbits).
    const double edge_sigmas[] = {3e38, 2.89e38, 2.8899e38, 1.7976931348623157e308, 1e-300, 5e-324,
                                  1e-45, 1.2e-38, 1.0, 0.8493218002880191};
    for (int i = 0; i < 3000 + 10 * 4; ++i) {
        const double sigma = i >= 3000 ? edge_sigmas[(i - 3000) / 4]
            : std::ldexp((double)((next() >> 11) | (1ull << 52)), (int)(next() % 140) - 120 - 52);
        double clip;
        switch (i % 4) {
            case 0: clip = 0.0; break;
            case 1: clip = sigma * std::ldexp((double)(next() >> 11), -53) * (double)(1u << (next() % 24)); break;
            default: clip = std::ldexp((double)((next() >> 11) | (1ull << 52)), (int)(next() % 160) - 100 - 52); break;
        }
        const uint32_t p = 1 + (uint32_t)(next() % 41);
        float a = 0.0f;
        const bool ok1 = rg::binary_multiplier_from_requested_scale(sigma, &a);
        rg::NormalizedProfile np{};
        const bool ok2 = ok1 && rg::normalized_profile_new(a, clip, p, &np);
        std::printf("D %" PRIu64 " %" PRIu64 " %u %d %u %d %" PRId64 " %" PRIu64 "\n", f64_bits(sigma),
                    f64_bits(clip), p, ok1 ? 1 : 0, ok1 ? f32_bits(a) : 0u, ok2 ? 1 : 0,
                    ok2 ? np.clip_cells : 0, ok2 ? f64_bits(np.inv_grid) : 0);
    }
    // Profiles, centers and finalizer indices.
    const double sigmas[] = {1.0, 0.37, 1e-3, 12.5, 3e5};
    const double clips[] = {1.0, 0.5, 2.75, 1e-6, 100.0};
    const uint32_t ps[] = {1, 8, 20, 41};
    for (double sigma : sigmas)
        for (double clip : clips)
            for (uint32_t p : ps) {
                float a;
                if (!rg::binary_multiplier_from_requested_scale(sigma, &a)) continue;
                rg::NormalizedProfile np;
                if (!rg::normalized_profile_new(a, clip, p, &np)) continue;
                std::printf("P %u %" PRIu64 " %u %" PRId64 " %" PRId64 " %" PRIu64 "\n", f32_bits(a),
                            f64_bits(clip), p, np.clip_cells, np.clip_release, f64_bits(np.inv_grid));
                for (int i = 0; i < 30; ++i) {
                    const int64_t cr = np.clip_release;
                    int64_t idx;
                    switch (i % 6) {
                        case 0: idx = 1; break;
                        case 1: idx = cr; break;
                        case 2: idx = cr == 0 ? 0 : (int64_t)(next() % (uint64_t)(2 * cr + 1)) - cr; break;
                        case 3: idx = (int64_t)(next() >> 3) * ((next() & 1) ? 1 : -1); break;   // beyond the clip
                        case 4: idx = (int64_t)(next() >> (3 + next() % 60)) * ((next() & 1) ? 1 : -1); break;
                        default: idx = -cr; break;
                    }
                    float out;
                    const bool ok = rg::normalized_index_to_f32(np, idx, &out);
                    std::printf("F %u %u %" PRId64 " %d %u\n", f32_bits(a), p, idx, ok ? 1 : 0,
                                ok ? f32_bits(out) : 0u);
                }
                for (int i = 0; i < 40; ++i) {
                    double mu;
                    switch (i % 4) {
                        case 0: mu = (double)(int64_t)(next() >> 11) / 9007199254740992.0 * 2.0 * clip - clip; break;
                        case 1: mu = f64_of(next() & 0x7fefffffffffffffull) * ((next() & 1) ? 1 : -1); break;
                        case 2: mu = std::ldexp((double)(next() >> 11), -(int)(next() % 1200)); break;
                        default: mu = (i % 8 == 3) ? clip : -clip; break;
                    }
                    if (!std::isfinite(mu)) continue;
                    const int64_t c = rg::normalized_center(np, mu);
                    std::printf("C %u %" PRIu64 " %u %" PRIu64 " %" PRId64 "\n", f32_bits(a), f64_bits(clip), p,
                                f64_bits(mu), c);
                    const uint64_t k = (i % 3 == 0) ? next() % 4 : next() % 185363;
                    const uint64_t j = next() >> 4;
                    const bool neg = next() & 1;
                    int64_t index;
                    const bool ok = rg::normalized_resolve(np, c, k, j, 60, neg, &index);
                    if (!ok) { std::printf("X unresolved\n"); continue; }
                    std::printf("I %u %" PRIu64 " %u %" PRId64 " %" PRIu64 " %" PRIu64 " %d %" PRId64 "\n", f32_bits(a),
                                f64_bits(clip), p, c, k, j, neg ? 1 : 0, index);
                    // Lazy resolution: the first depth (in whole nibbles from 8) at
                    // which the J prefix resolves; its index must be the full one.
                    // normalized_resolve at every nibble depth (Z), and the depth
                    // sequence of finalize_normalized from both packed depths (Q).
                    if (i % 2 == 0)
                        for (uint32_t d = 4; d <= 60; d += 4) {
                            int64_t z = 0;
                            const bool zok = rg::normalized_resolve(np, c, k, j >> (60 - d), d, neg, &z);
                            std::printf("Z %d %" PRId64 " %" PRIu64 " %" PRIu64 " %d %u %d %" PRId64 "\n",
                                        (int)p, c, k, j, neg ? 1 : 0, d, zok ? 1 : 0, zok ? z : 0);
                        }
                    for (uint32_t packed : {8u, 60u}) {
                        uint32_t depth = packed;
                        while (depth < np.start_depth) depth += 4;
                        int64_t q;
                        while (!rg::normalized_resolve(np, c, k, j >> (60 - depth), depth, neg, &q)) depth += 4;
                        std::printf("Q %d %" PRId64 " %" PRIu64 " %" PRIu64 " %d %u %u %" PRId64 "\n",
                                    (int)p, c, k, j, neg ? 1 : 0, packed, depth, q);
                    }
                    for (uint32_t d = 8; d <= 60; d += 4) {
                        int64_t lazy;
                        if (rg::normalized_resolve(np, c, k, j >> (60 - d), d, neg, &lazy)) {
                            std::printf("L %d %" PRId64 " %" PRIu64 " %" PRIu64 " %d %u %" PRId64 "\n",
                                        (int)p, c, k, j, neg ? 1 : 0, d, lazy);
                            break;
                        }
                    }
                }
            }
    // Shell decision of a terminated run n >= 8 (shell_from_run): near 8,
    // near K^2 and the run limit K^2 + 1, squares and random runs.
    {
        const uint64_t K = rg::NATIVE_SAMPLER_K_MAX;
        std::vector<uint64_t> runs;
        for (uint64_t n = 8; n < 200; ++n) runs.push_back(n);
        for (uint64_t n : {K * K - 1, K * K, K * K + 1, (K - 1) * (K - 1), (K + 1) * (K + 1) - 1})
            runs.push_back(n);
        for (int i = 0; i < 300; ++i) {
            const uint64_t r = next() % (K + 1);
            runs.push_back(r * r < 8 ? 8 : r * r);
            runs.push_back(8 + next() % (K * K - 7));
        }
        for (uint64_t n : runs) {
            uint64_t k = 0;
            const bool ok = rg::shell_from_run(n, &k);
            std::printf("S %" PRIu64 " %d %" PRIu64 "\n", n, ok ? 1 : 0, ok ? k : 0);
        }
    }
    // binary32 encoding on synthetic profiles with extreme output exponents, to
    // exercise the overflow/subnormal failure path (G: m_a, s, index, ok, bits).
    for (int i = 0; i < 3000; ++i) {
        rg::NormalizedProfile np{};
        np.scale_mantissa = (uint32_t)((1u << 23) | (next() & 0x7FFFFFu));
        np.out_exponent = (int32_t)(next() % 400) - 230;
        const int64_t idx = (int64_t)(next() >> (1 + next() % 63)) * ((next() & 1) ? 1 : -1);
        float out;
        const bool ok = rg::normalized_index_to_f32(np, idx, &out);
        std::printf("G %u %d %" PRId64 " %d %u\n", np.scale_mantissa, np.out_exponent, idx, ok ? 1 : 0,
                    ok ? f32_bits(out) : 0u);
    }
    // Acceptance tapes: the Lean model's bit order is (k < 4) V[0,8) u8 V[8,16)
    // J[8,60) V[16,L) and (k >= 4) u8 J[8,60) V[0,L); V is L = n + 63 bits.
    for (int i = 0; i < 3000; ++i) {
        const uint64_t k = (i % 3 == 0) ? 4 + next() % 27 : next() % 4;
        const uint64_t j = next() >> 4;
        uint64_t n, r;
        rg::k2_exponent(k, j + 1, &n, &r);
        const uint64_t E = rg::k2_pow2_neg(r);
        const uint32_t L = (uint32_t)n + 63;
        const unsigned __int128 top = (unsigned __int128)1 << L;
        unsigned __int128 V;
        const unsigned __int128 rnd = ((unsigned __int128)next() << 64) | next();
        switch (i % 5) {
            case 0: V = rnd % top; break;
            case 1: V = E - 1; break;
            case 2: V = E; break;
            case 3: V = (E + 1) % top; break;
            default: V = (((unsigned __int128)E >> (L - 16)) << (L - 16)) | (rnd % ((unsigned __int128)1 << (L - 16))); break;
        }
        BitTape tape;
        if (k < 4) {
            tape.push(V >> (L - 8), 8);
            tape.push(j >> 52, 8);
            tape.push((V >> (L - 16)) & 0xFF, 8);
            tape.push(j & ((1ull << 52) - 1), 52);
            tape.push(V & (((unsigned __int128)1 << (L - 16)) - 1), L - 16);
        } else {
            tape.push(j >> 52, 8);
            tape.push(j & ((1ull << 52) - 1), 52);
            tape.push(V, L);
        }
        rg::PackedUniform60 x{};
        const bool acc = rg::k2_accept_core(tape, k, x);
        // On accept, the packed uniform must be the J prefix of its level:
        // 8 bits (early table accept, J suffix drawn later) or all 60.
        const uint32_t level = (uint32_t)(x.v & 0xFu);
        if (acc && !((level == 2 && k < 4 && (x.v >> 4) == (j >> 52)) || (level == 15 && (x.v >> 4) == j))) {
            std::fprintf(stderr, "packed J mismatch\n");
            return 1;
        }
        std::printf("A %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 " %d %u\n", k, j,
                    (uint64_t)(V >> 64), (uint64_t)V, acc ? 1 : 0, acc ? level : 0u);
    }
    // ChaCha20 grouped units and key derivation on pseudorandom keys.
    for (int i = 0; i < 300; ++i) {
        uint32_t key[8];
        for (auto& w : key) w = (uint32_t)next();
        const uint64_t sample = (i % 3 == 0) ? next() : next() % 64;
        const uint64_t limit = rg::ENTROPY_COUNTER_LIMIT;
        const uint64_t counter = (i % 5 == 0) ? 0 : (i % 7 == 0) ? limit - 1 - next() % 8 : next() % 64;
        const rg::EntropyBlock128 b = rg::chacha_grouped_unit(key, sample, counter);
        std::printf("U");
        for (uint32_t w : key) std::printf(" %u", w);
        std::printf(" %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", sample, counter, b.lo, b.hi);
        const rg::EntropySchedule sch = rg::derive_sampler_schedule(key);
        std::printf("K");
        for (uint32_t w : key) std::printf(" %u", w);
        for (uint32_t w : sch.key) std::printf(" %u", w);
        std::printf("\n");
    }
    // Raw k2_exponent on edge words: K_MAX, m = 1, 2^32 (n2_lo = 0), 2^60.
    {
        const uint64_t xk[] = {0, 1, 3, 4, 185361, 185362};
        const uint64_t xm[] = {1, 2, (1ull << 32), (1ull << 32) + 1, (1ull << 52), (1ull << 60) - 1, (1ull << 60)};
        for (uint64_t k : xk)
            for (uint64_t m : xm) {
                uint64_t n, r;
                rg::k2_exponent(k, m, &n, &r);
                std::printf("X %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", k, m, n, r);
            }
        for (int i = 0; i < 200; ++i) {
            const uint64_t k = next() % 185363, m = 1 + (next() >> 4);
            uint64_t n, r;
            rg::k2_exponent(k, m, &n, &r);
            std::printf("X %" PRIu64 " %" PRIu64 " %" PRIu64 " %" PRIu64 "\n", k, m, n, r);
        }
    }
    // k2_pow2_neg on edge fractions: zero, all-F, single digits, random.
    {
        std::vector<uint64_t> rs = {0, (1ull << 48) - 1, 1, 0xF, 0xF00000000000ull, 0x800000000000ull};
        for (int t = 0; t < 12; ++t)
            for (uint64_t d = 1; d < 16; ++d) rs.push_back(d << (44 - 4 * t));
        for (int i = 0; i < 200; ++i) rs.push_back(next() >> 16);
        for (uint64_t r : rs) std::printf("W %" PRIu64 " %" PRIu64 "\n", r, rg::k2_pow2_neg(r));
    }
    // Sticky normalization edges: hi = 1 (sh = 1) and hi >= 2^22 (sh = 23).
    {
        const int64_t idxs[] = {1, (1ll << 41), (1ll << 42) - 1, (1ll << 41) + 1, (1ll << 62),
                                INT64_MAX, (1ll << 62) + 12345, (1ll << 40) * 3 + 1};
        const uint32_t mas[] = {1u << 23, (1u << 24) - 1, 0xC00001u};
        for (int64_t idx : idxs)
            for (uint32_t ma : mas)
                for (int sgn = 0; sgn < 2; ++sgn) {
                    rg::NormalizedProfile np{};
                    np.scale_mantissa = ma;
                    np.out_exponent = -100;
                    const int64_t v = sgn ? -idx : idx;
                    float out;
                    const bool ok = rg::normalized_index_to_f32(np, v, &out);
                    std::printf("G %u %d %" PRId64 " %d %u\n", ma, np.out_exponent, v, ok ? 1 : 0,
                                ok ? f32_bits(out) : 0u);
                }
    }
    // End-to-end coordinates on the entropy stream (R lines).
    for (int i = 0; i < 1600; ++i) {
        rg::EntropySchedule schedule{};
        for (auto& w : schedule.key) w = (uint32_t)next();
        schedule.valid = true;
        const uint64_t sample = next() % 4096;
        // Profile: a positive normal a, a clip (zero for some), a precision.
        const float a = std::ldexp(1.0f + (float)(next() % 1000) / 1000.0f, (int)(next() % 21) - 10);
        const double clip = (i % 17 == 0) ? 0.0 : (double)a * std::ldexp((double)(next() >> 11), -53) * (double)(1u << (next() % 20));
        const uint32_t p = 1 + (uint32_t)(next() % 41);
        rg::NormalizedProfile np{};
        if (!rg::normalized_profile_new(a, clip, p, &np)) continue;
        const double mu = clip * (std::ldexp((double)(next() >> 11), -52) - 1.0) * 1.25;
        const int64_t C = np.clip_cells == 0 ? 0 : rg::normalized_center(np, mu);
        // Unit 0: the real unit, or a crafted run of ones (shells 0..k, word
        // and cache crossings) followed by random bits.
        rg::EntropyBlock128 u0 = rg::chacha_grouped_unit(schedule.key, sample, 0);
        const uint32_t mode = (uint32_t)(i % 4);
        if (mode == 1) {
            const uint32_t n = (i % 8 == 1) ? 9 + (uint32_t)(next() % 16) : (uint32_t)(next() % 40);
            u0.lo = (next() << (n + 1)) | ((1ull << n) - 1);
        } else if (mode == 2) {
            const uint32_t n = (uint32_t)(next() % 40);
            u0.lo = ~0ull;
            u0.hi = (next() << (n + 1)) | ((1ull << n) - 1);
        } else if (i % 8 == 3) {
            u0.lo = ~0ull;   // the run crosses unit 0: draw_ones_run refills mid-scan
            u0.hi = ~0ull;
        }
        rg::NativeEntropy e;
        rg::entropy_init(e, schedule, sample);
        rg::entropy_preload_first(e, u0.lo, u0.hi);
        uint32_t failed = 0;
        rg::AcceptedTrace trace{};
        rg::ProposalResult res;
        do { res = rg::proposal_step(e, failed, &trace); } while (res == rg::ProposalResult::retry);
        const bool accepted = res == rg::ProposalResult::accepted;
        uint64_t used = e.counter;
        int fst = 0;
        uint32_t fbits = 0;
        uint64_t fctr = 0;
        uint32_t favail = 0;
        if (accepted) {
            auto f = rg::entropy_resume_from_tail(schedule, sample, rg::trace_tail(trace));
            float value;
            const auto cr = rg::finalize_normalized(np, rg::trace_k(trace), rg::trace_prefix(trace), mu, f, &value);
            fst = cr == rg::CERT_OUTPUT ? 1 : 0;
            fbits = fst ? f32_bits(value) : 0u;
            fctr = f.counter;
            favail = f.available;
            if (f.counter > used) used = f.counter;
        }
        const rg::EntropyTail64 tail = rg::trace_tail(trace);
        std::printf("R %u %d %" PRId64 " %u %" PRId64 " %d %" PRIu64 " %" PRIu64 " %" PRIu64 " %u %" PRIu64
                    " %d %u %" PRIu64 " %u %" PRIu64,
                    np.scale_mantissa, np.out_exponent, np.clip_cells, np.lattice_shift, C,
                    accepted ? 1 : 0, accepted ? rg::trace_k(trace) : 0, accepted ? trace.prefix : 0,
                    accepted ? tail.bits : 0, accepted ? (unsigned)tail.count : 0u,
                    accepted ? tail.next_counter : 0, fst, fbits, fctr, favail, used);
        for (uint64_t c = 0; c < used; ++c) {
            const rg::EntropyBlock128 b = c == 0 ? u0 : rg::chacha_grouped_unit(schedule.key, sample, c);
            std::printf(" %" PRIu64 " %" PRIu64, b.lo, b.hi);
        }
        std::printf("\n");
    }
    return 0;
}
