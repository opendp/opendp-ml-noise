// K2 conformance: independent wide-integer arithmetic, every filter row,
// shared acceptance tapes, and production entropy integration.
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <random>

#include "sampler.h"
#include "test_entropy.h"

namespace {

int failures = 0;
void expect(bool cond, const char* what) {
    if (!cond) {
        std::fprintf(stderr, "FAIL: %s\n", what);
        failures++;
    }
}

// ---------------------------------------------------------------- [certify]
// G_k(j) = E 2^-(n+63). The table is certified iff, for every 8-bit cell,
//   A 2^-16 <= G(highest 60-bit cell)  and  R 2^-16 >= G(lowest 60-bit cell).
void certify_table() {
    size_t rows = 0, bad = 0;
    uint64_t accept_mass = 0, reject_mass = 0;
    for (uint64_t k = 0; k < rg::K2_TABLE_SHELLS; ++k) {
        for (uint32_t u8 = 0; u8 < 256; ++u8) {
            const uint32_t entry = rg::K2_TABLE_HOST[k][u8];
            const uint64_t A = entry & 0xFFFFu, R = (uint64_t)(entry >> 16) + 1u;
            uint64_t n_lo, r_lo, n_hi, r_hi;
            rg::k2_exponent(k, ((uint64_t)u8 << 52) + 1u, &n_lo, &r_lo);              // lowest cell
            rg::k2_exponent(k, ((uint64_t)(u8 + 1) << 52), &n_hi, &r_hi);           // highest cell
            const uint64_t E_lo = rg::k2_pow2_neg(r_lo), E_hi = rg::k2_pow2_neg(r_hi);
            // A 2^-16 <= E_hi 2^-(n_hi+63)  <=>  A <= floor(E_hi / 2^(n_hi+47))
            const uint64_t s_hi = n_hi + 47u, s_lo = n_lo + 47u;
            const uint64_t gmin16 = s_hi >= 64 ? 0 : (E_hi >> s_hi);
            // R 2^-16 >= E_lo 2^-(n_lo+63)  <=>  R >= ceil(E_lo / 2^(n_lo+47))
            const uint64_t gmax16 = s_lo >= 64 ? 1 :
                (E_lo >> s_lo) + (((E_lo & ((1ull << s_lo) - 1u)) != 0) ? 1u : 0u);
            if (!(A <= gmin16 && R >= gmax16 && A <= R && R <= 65536u)) ++bad;
            accept_mass += A;
            reject_mass += 65536u - R;
            ++rows;
        }
    }
    char label[160];
    std::snprintf(label, sizeof(label), "[certify] %zu table rows re-certified from the C++ law, %zu bad",
                  rows, bad);
    expect(bad == 0, label);
    std::printf("%s (decided mass shells 0-3: accept %.4f reject %.4f)\n", label,
                accept_mass / (4.0 * 256 * 65536), reject_mass / (4.0 * 256 * 65536));
}

// ------------------------------------------------------------------- [tape]
// A tape source returns successive w-bit slices of a long bit string, most
// significant first -- the convention k2_accept_core reads U and V in.
struct Tape {
    uint64_t words[4];   // 256 bits, word 0 first, MSB first within a word
    uint32_t pos = 0;
    uint32_t bit(uint32_t i) const { return (uint32_t)(words[i >> 6] >> (63 - (i & 63))) & 1u; }
    uint64_t operator()(uint32_t w) {
        uint64_t out = 0;
        for (uint32_t i = 0; i < w; ++i) out = (out << 1) | bit(pos + i);
        pos += w;
        return out;
    }
};

// Interleave the independent U and V tapes in the production draw order.
// The two first bytes occupy the low and high half of a single draw.
struct JointTape {
    Tape u, v;
    uint64_t operator()(uint32_t width) {
        if (u.pos == 0 && width == 16) {
            const uint64_t a = u(8), b = v(8);
            return a | (b << 8);
        }
        if (u.pos == 0 || width == 52) return u(width);
        return v(width);
    }
};

// Independent wide-integer arithmetic, including the full public shell range.
struct Threshold { uint64_t n, r, e; };

Threshold reference_threshold(uint64_t k, uint64_t m64) {
    // x^ 2^48 = ceil((2k m 2^60 + m^2) / 2^72) with 256-bit-safe evaluation via
    // two __int128 halves: write it as ceil(2km / 2^12 + m^2 / 2^72).
    const unsigned __int128 m = m64;
    const unsigned __int128 a = (unsigned __int128)(2u * k) * m;            // < 2^83
    const unsigned __int128 sq = m * m;                                       // <= 2^120
    const unsigned __int128 whole = (a >> 12) + (sq >> 72);
    const unsigned __int128 rem = ((a & 0xFFF) << 60) + (sq & (((unsigned __int128)1 << 72) - 1));
    const unsigned __int128 x = whole + (rem >> 72) + ((rem & (((unsigned __int128)1 << 72) - 1)) != 0);
    const uint64_t n = (uint64_t)(x >> 48), r = (uint64_t)(x & ((1ull << 48) - 1));
    // E by the law's definition, recomputed here with __int128 products.
    unsigned __int128 acc = (unsigned __int128)1 << 63;
    for (int t = 0; t < 12; ++t) {
        const uint32_t d = (uint32_t)(r >> (44 - 4 * t)) & 0xF;
        if (d) acc = (acc * rg::K2_POW2_CHUNK_HOST[t][d]) >> 64;
    }
    return {n, r, (uint64_t)acc};
}

void arithmetic_tests() {
    std::mt19937_64 rng(34);
    auto check = [](uint64_t k, uint64_t m) {
        const auto ref = reference_threshold(k, m);
        uint64_t n, r;
        rg::k2_exponent(k, m, &n, &r);
        expect(n == ref.n && r == ref.r && rg::k2_pow2_neg(r) == ref.e,
               "exponent and threshold match independent wide-integer law");
    };
    const uint64_t ks[] = {0, 1, 2, 3, 7, 100, rg::NATIVE_SAMPLER_K_MAX};
    const uint64_t ms[] = {1, 2, 3, 1ull << 59, (1ull << 60) - 1, 1ull << 60};
    for (auto k : ks) for (auto m : ms) check(k, m);
    for (int i = 0; i < 4000; ++i)
        check(rng() % (rg::NATIVE_SAMPLER_K_MAX + 1), (rng() >> 4) + 1);
}

// Independent decision on the complete V prefix; the tape tests use shells
// with n + 63 <= 127 so the prefix fits a host integer.
int reference_decision(uint64_t k, uint64_t u60, const Tape& v) {
    const auto [n, r, acc] = reference_threshold(k, u60 + 1);
    const uint64_t L = n + 63;
    if (L > 127) return -1;   // not representable here; caller skips
    unsigned __int128 vpref = 0;
    for (uint64_t i = 0; i < L; ++i) vpref = (vpref << 1) | v.bit((uint32_t)i);
    return vpref < acc ? 1 : 0;
}

void tape_tests() {
    std::mt19937_64 rng(3232);
    uint64_t trials = 0, resolver = 0, bad_filter = 0, bad_prefix = 0, skipped = 0;
    for (int iter = 0; iter < 2000000; ++iter) {
        const uint64_t k = (iter % 8 < 6) ? (uint64_t)(iter % 4) : (uint64_t)(4 + rng() % 4);
        uint64_t u60 = rng() >> 4;
        Tape v{{rng(), rng(), rng(), rng()}};
        // Half the trials land V in the table's unresolved band for this U.
        if ((iter & 1) && k < 4) {
            const uint32_t entry = rg::K2_TABLE_HOST[k][u60 >> 52];
            const uint32_t A = entry & 0xFFFF, R1 = entry >> 16;
            if (R1 >= A) {
                const uint64_t v16 = A + rng() % (R1 - A + 1);
                v.words[0] = (v.words[0] & ~(0xFFFFull << 48)) | (v16 << 48);
                ++resolver;
            }
        }
        const int ref = reference_decision(k, u60, v);
        if (ref < 0) { ++skipped; continue; }
        Tape u{{u60 << 4, 0, 0, 0}};
        JointTape tape{u, v};
        auto xf = rg::packed_new();
        const bool accepted = rg::k2_accept_core(tape, k, xf);
        ++trials;
        if (accepted != bool(ref)) ++bad_filter;
        // An accepted prefix must be a prefix of U itself.
        if (accepted) {
            const uint32_t d = rg::packed_depth(xf);
            if (rg::packed_prefix(xf) != (u60 >> (60 - d))) ++bad_prefix;
        }
    }
    char label[200];
    std::snprintf(label, sizeof(label),
                  "[tape] production draw order==reference on %llu tapes (%llu aimed at the resolver, %llu skipped): "
                  "decision bad %llu, prefix bad %llu",
                  (unsigned long long)trials, (unsigned long long)resolver,
                  (unsigned long long)skipped, (unsigned long long)bad_filter,
                  (unsigned long long)bad_prefix);
    expect(bad_filter == 0 && bad_prefix == 0 && skipped == 0, label);
    std::printf("%s\n", label);
}

// --------------------------------------------------------------- [sampled]
// Acceptance frequencies on the actual joint-draw entropy path, against
// numerical quadrature of G. This is a statistical regression test, not a proof.
void sampled_acceptance_tests() {
    for (uint64_t k = 0; k < 6; ++k) {
        double expect_rate = 0.0;
        constexpr int cells = 1 << 16;
        for (int c = 0; c < cells; ++c) {
            // average of the law over the cell, by its two extreme 60-bit points
            uint64_t n, r;
            rg::k2_exponent(k, ((uint64_t)c << 44) + 1, &n, &r);
            const double g_lo = std::ldexp((double)rg::k2_pow2_neg(r), -(int)(n + 63));
            rg::k2_exponent(k, ((uint64_t)(c + 1) << 44), &n, &r);
            const double g_hi = std::ldexp((double)rg::k2_pow2_neg(r), -(int)(n + 63));
            expect_rate += 0.5 * (g_lo + g_hi) / cells;
        }
        const auto schedule = rg::test_schedule(32);
        constexpr uint64_t trials = 400000;
        uint64_t accepted = 0;
        for (uint64_t s = 0; s < trials; ++s) {
            rg::NativeEntropy e;
            rg::entropy_init(e, schedule, s + (k << 40));
            rg::PackedUniform60 x = rg::packed_new();
            if (rg::accept_fraction_k2(e, k, x)) ++accepted;
        }
        const double observed = (double)accepted / trials;
        const double sd = std::sqrt(expect_rate * (1 - expect_rate) / trials);
        char label[160];
        std::snprintf(label, sizeof(label),
                      "[sampled] shell %llu acceptance observed %.5f law %.5f (z=%.2f)",
                      (unsigned long long)k, observed, expect_rate, (observed - expect_rate) / sd);
        expect(std::fabs(observed - expect_rate) < 5 * sd, label);
        std::printf("%s\n", label);
    }
}

// Exercise adjacent thresholds and range bounds on random r.
void pow2_sanity() {
    std::mt19937_64 rng(77);
    uint64_t bad = 0;
    for (int i = 0; i < 1000000; ++i) {
        const uint64_t r = rng() & ((1ull << 48) - 2);
        const uint64_t a = rg::k2_pow2_neg(r), b = rg::k2_pow2_neg(r + 1);
        if (!(a > b && a <= (1ull << 63) && b > (1ull << 62))) ++bad;
        const double ideal = std::ldexp(std::exp2(-std::ldexp((double)r, -48)), 63);
        if (std::fabs((double)a - ideal) > ideal * 1e-15) ++bad;
    }
    expect(rg::k2_pow2_neg(0) == (1ull << 63), "E(0) represents probability one exactly");
    expect(bad == 0, "E decreasing and close to 2^63 2^-r on 10^6 random r");
}

}  // namespace

int main() {
    arithmetic_tests();
    certify_table();
    pow2_sanity();
    tape_tests();
    sampled_acceptance_tests();
    if (failures) {
        std::fprintf(stderr, "%d K2 check(s) failed\n", failures);
        return 1;
    }
    std::printf("all K2 host checks passed\n");
    return 0;
}
