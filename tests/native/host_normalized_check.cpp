// Exact normalized-lattice conformance against reference_normalized.h.
//
//   profile   R, fl(2^q/a), the clip index and eligibility vs the reference
//   center    C vs the exact-product reference; the forward-error bound
//   interval  every lazy decision at every depth vs the reference index of
//             the two extreme completions: resolved iff they agree (so the
//             lazy test neither guesses nor abstains needlessly)
//   f32       the index-to-binary32 map, including ties and 88-bit products
//   tape      end to end on producer tapes, with the bit budget measured
//   extremes  k = K_MAX, |C| = R, depth-60 prefixes: the int64 bounds
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <limits>
#include <random>

#include "normalized_lattice.h"
#include "test_sampler.h"
#include "reference_normalized.h"

namespace {

using reference::i128;
int failures = 0;
uint64_t checks = 0;

void expect(bool ok, const char* what) {
    ++checks;
    if (!ok && failures++ < 20) std::fprintf(stderr, "FAIL: %s\n", what);
}

std::mt19937_64 rng(0x056);
uint64_t urand(uint64_t n) { return n == 0 ? 0 : rng() % n; }

constexpr uint32_t PRECISIONS[] = {1u, 2u, 8u, 11u, 12u, 16u, 23u, 32u, 40u, 41u};

// a spread of multipliers: powers of two, the binade ends, DP-SGD-like values
float pick_multiplier() {
    switch (urand(6)) {
        case 0: return std::ldexp(1.0f, (int)urand(20) - 10);
        case 1: return std::nextafter(std::ldexp(2.0f, (int)urand(20) - 10), 0.0f);  // m_a = 2^24-1
        case 2: return 1.1774101f;   // sqrt(2 ln 2), sigma = 1
        default: {
            const uint32_t bits = ((uint32_t)(127 + (int)urand(30) - 15) << 23) | (uint32_t)urand(1u << 23);
            float a; std::memcpy(&a, &bits, 4); return a;
        }
    }
}

double pick_clip(float a) {   // up to the support bound a K_MAX / 2
    const double limit = (double)a * (double)rg::NATIVE_SAMPLER_K_MAX / 2.0;
    switch (urand(4)) {
        case 0: return (double)a * (double)(1 + urand(64));
        case 1: return limit * std::ldexp(1.0, -(int)urand(40));
        case 2: return limit;
        default: return (double)a * std::ldexp((double)(rng() >> 11), -53) * 1000.0;
    }
}

// 2R > 2^q K, decided exactly by the reference's clip radius
bool beyond_support(float a, double clip) {
    int e = 0;
    const float f = std::frexp(a, &e);
    const i128 R = reference::clip_radius((uint64_t)std::ldexp((double)f, 24), e - 24, clip);
    return 2 * R > ((i128)rg::NATIVE_SAMPLER_K_MAX << 42);
}

bool make_both(float a, double clip, uint32_t p, rg::NormalizedProfile* np, reference::Profile* rp) {
    const bool shipped = rg::normalized_profile_new(a, clip, p, np);
    const bool reference = reference::make_profile(a, clip, p, rp);
    return shipped && reference;
}

// ---------------------------------------------------------------- profile
void profile_tests() {
    // Exercise the public scale conversion, including the boundaries between
    // binary32 subnormals, normals, binades and overflow. The result must be
    // the least float at or above the conservative binary64 target.
    const double c_up = 0x1.2d6abe44afc44p+0;
    for (uint32_t e = 0; e < 255; ++e) {
        for (uint32_t m : {0u, 1u, 0x7ffffeu, 0x7fffffu}) {
            const float a = rg::f32_from_bits((e << 23) | m);
            if (a == 0.0f) continue;
            const double s = double(a) / c_up;
            for (double sigma : {std::nextafter(s, 0.0), s,
                                 std::nextafter(s, std::numeric_limits<double>::infinity())}) {
                const double target = std::nextafter(sigma * c_up,
                    std::numeric_limits<double>::infinity());
                float actual;
                const bool ok = rg::binary_multiplier_from_requested_scale(sigma, &actual);
                expect(ok == (target <= double(std::numeric_limits<float>::max())),
                       "scale: overflow eligibility");
                if (ok)
                    expect(double(actual) >= target &&
                           double(std::nextafter(actual, 0.0f)) < target,
                           "scale: least binary32 above the conservative target");
            }
        }
    }
    float tiny;
    expect(rg::binary_multiplier_from_requested_scale(
               std::numeric_limits<double>::denorm_min(), &tiny) &&
           tiny == std::numeric_limits<float>::denorm_min(),
           "scale: positive input rounds upward even below binary32 range");
    expect(!rg::binary_multiplier_from_requested_scale(
               std::numeric_limits<double>::max(), &tiny),
           "scale: binary64 product overflow rejected");

    uint64_t built = 0;
    for (int n = 0; n < 20000; ++n) {
        const float a = pick_multiplier();
        const double clip = pick_clip(a);
        const uint32_t p = PRECISIONS[urand(sizeof(PRECISIONS) / sizeof(PRECISIONS[0]))];
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(a, clip, p, &np, &rp)) continue;
        ++built;
        expect((i128)np.clip_cells == rp.R, "profile: clip radius R");
        expect(np.inv_grid == rp.inv_grid, "profile: fl(2^q / a)");
        expect((i128)np.clip_release == rp.clip_release, "profile: clip index RN_even(R / 2^t)");
        expect((uint64_t)np.scale_mantissa == rp.m_a, "profile: m_a");
        // the clip point is on the grid and within the public clip
        expect((long double)np.clip_cells * a / std::ldexp(1.0L, 42) <= (long double)clip * (1 + 1e-18L),
               "profile: R g <= clip");
    }
    expect(built > 15000, "profile: most random profiles are eligible");

    rg::NormalizedProfile np;
    expect(!rg::normalized_profile_new(1.0f, 1.0, 0, &np), "profile: p = 0 rejected");
    expect(!rg::normalized_profile_new(1.0f, 1.0, 42, &np), "profile: p = q rejected (t >= 1)");
    expect(rg::normalized_profile_new(1.0f, 1.0, 41, &np), "profile: p = q - 1 accepted");
    const double limit = (double)rg::NATIVE_SAMPLER_K_MAX / 2.0;
    expect(rg::normalized_profile_new(1.0f, limit, 11, &np), "profile: clip = a K_MAX / 2 accepted");
    expect(!rg::normalized_profile_new(1.0f, std::nextafter(limit + 1.0, 1e30), 11, &np),
           "profile: clip beyond the support bound rejected");
    expect(!rg::normalized_profile_new(1.0f, -1.0, 11, &np), "profile: negative clip rejected");
    expect(!rg::normalized_profile_new(1.0f, INFINITY, 11, &np), "profile: infinite clip rejected");
    expect(!rg::normalized_profile_new(-1.0f, 1.0, 11, &np), "profile: negative multiplier rejected");
    expect(!rg::normalized_profile_new(std::numeric_limits<float>::denorm_min(), 0.0, 11, &np),
           "profile: subnormal multiplier rejected");
    // h_p below the normal range: a 2^-41 with a = 2^-90 is 2^-131
    expect(!rg::normalized_profile_new(std::ldexp(1.0f, -90), std::ldexp(1.0, -80), 41, &np),
           "profile: subnormal releases rejected");
    // releases beyond FLT_MAX: clip ~ 2^127 * 2^18
    expect(!rg::normalized_profile_new(std::ldexp(1.0f, 120), std::ldexp(1.0, 135), 11, &np),
           "profile: overflowing releases rejected");
    expect(rg::normalized_profile_new(1.0f, 0.0, 11, &np) && np.clip_cells == 0, "profile: clip 0");
}

// ---------------------------------------------------------------- center
void center_tests() {
    for (int n = 0; n < 3000; ++n) {
        const float a = pick_multiplier();
        const double clip = pick_clip(a);
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(a, clip, 11, &np, &rp)) continue;
        for (int m = 0; m < 50; ++m) {
            double mu;
            switch (urand(5)) {
                case 0: mu = clip * (2.0 * std::ldexp((double)(rng() >> 11), -53) - 1.0); break;
                case 1: mu = std::ldexp((double)(int64_t)(rng() >> 20), -(int)urand(1100)); break;
                case 2: mu = (urand(2) ? 1 : -1) * clip * (1 + std::ldexp(1.0, -(int)urand(60))); break;
                case 3: mu = (double)a * std::ldexp((double)(int64_t)urand(1u << 30), -42) * (urand(2) ? 1 : -1); break;
                default: mu = urand(2) ? 0.0 : -0.0;
            }
            const int64_t c = rg::normalized_center(np, mu);
            expect((i128)c == reference::center(rp, mu), "center: C equals the exact-product reference");
            // forward error: |C - clamp(mu) 2^q / a| <= 1/2 + (2u + u^2) |x|, checked in long double
            const long double mc = std::fmin(std::fmax(mu, -clip), clip);
            const long double exact = mc * std::ldexp(1.0L, 42) / (long double)a;
            const long double bound = 0.5L + (2.0L * std::ldexp(1.0L, -53) + std::ldexp(1.0L, -106)) *
                                      std::fabs(exact) + std::ldexp(std::fabs(exact), -60);
            if ((i128)c != rp.R && (i128)c != -rp.R)   // the integer clamp only moves C toward exact
                expect(std::fabs((long double)c - exact) <= bound, "center: forward-error bound");
            else
                expect(std::fabs((long double)c) <= std::fabs(exact) + bound, "center: clamp is inward");
        }
        // monotone in mu
        double xs[16]; for (double& x : xs) x = clip * (2.0 * std::ldexp((double)(rng() >> 11), -53) - 1.0);
        std::sort(xs, xs + 16);
        for (int i = 1; i < 16; ++i)
            expect(rg::normalized_center(np, xs[i - 1]) <= rg::normalized_center(np, xs[i]), "center: monotone");
    }
}

// ---------------------------------------------------------------- interval
// The lazy decision at depth r against the reference index of the smallest
// and largest q-bit completions of the prefix. The index is monotone in j for
// a fixed sign, so the range is exactly the closed range between those two.
void check_interval(const rg::NormalizedProfile& np, const reference::Profile& rp, int64_t c,
                    uint64_t k, uint64_t prefix, uint32_t depth, bool negative,
                    uint64_t* resolved, uint64_t* unresolved) {
    int64_t index = 0;
    const bool done = rg::normalized_resolve(np, c, k, prefix, depth, negative, &index);
    uint64_t j_min, j_max;
    if (depth >= 42) { j_min = j_max = prefix >> (depth - 42); }
    else {
        j_min = prefix << (42 - depth);
        j_max = j_min + ((1ull << (42 - depth)) - 1);
    }
    const i128 a = reference::index_of(rp, c, k, j_min, negative);
    const i128 b = reference::index_of(rp, c, k, j_max, negative);
    expect(done == (a == b), "interval: resolved iff both extreme completions agree");
    if (done) expect((i128)index == a, "interval: the resolved index is the reference's");
    if (depth >= 42) expect(done, "interval: depth >= q always resolves");
    ++(done ? *resolved : *unresolved);
}

int64_t pick_center(const rg::NormalizedProfile& np) {
    const int64_t R = np.clip_cells;
    const int64_t half = (int64_t)1 << (np.lattice_shift - 1);
    const int64_t cell = (int64_t)1 << np.lattice_shift;
    switch (urand(7)) {
        case 0: return R;
        case 1: return -R;
        case 2: return (int64_t)urand((uint64_t)R + 1) * (urand(2) ? 1 : -1);
        case 3: return std::min<int64_t>(R, std::max<int64_t>(-R, R - (int64_t)urand(1u << 20)));
        case 4: {   // a midpoint, or one away
            const int64_t m = ((int64_t)urand((uint64_t)R / cell + 1)) * cell + half - 1 + (int64_t)urand(3);
            return std::min<int64_t>(R, m);
        }
        case 5: return 0;
        default: return (int64_t)urand(1u << 16) - (1 << 15);
    }
}

uint64_t pick_k() {
    switch (urand(6)) {
        case 0: return rg::NATIVE_SAMPLER_K_MAX;
        case 1: return urand(rg::NATIVE_SAMPLER_K_MAX + 1);
        default: return urand(4);
    }
}

void interval_tests() {
    uint64_t resolved = 0, unresolved = 0;
    for (int n = 0; n < 4000; ++n) {
        const float a = pick_multiplier();
        const double clip = pick_clip(a);
        const uint32_t p = PRECISIONS[urand(sizeof(PRECISIONS) / sizeof(PRECISIONS[0]))];
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(a, clip, p, &np, &rp)) continue;
        for (int m = 0; m < 100; ++m) {
            const int64_t c = pick_center(np);
            const uint64_t k = pick_k();
            const bool negative = urand(2);
            const uint32_t depth = urand(8) == 0 ? 60u : 4u * (uint32_t)urand(12);
            uint64_t prefix = depth == 0 ? 0 : (rng() >> (64 - depth));
            if (urand(4) == 0 && depth > 0) prefix = urand(2) ? 0 : (depth == 64 ? ~0ull : (1ull << depth) - 1);
            check_interval(np, rp, c, k, prefix, depth, negative, &resolved, &unresolved);
        }
    }
    // Interior intervals straddling the clip points and midpoints exactly.
    for (uint32_t p : PRECISIONS) {
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(1.0f, 1000.0, p, &np, &rp)) { expect(false, "interval: profile"); continue; }
        const int64_t R = np.clip_cells;
        for (uint32_t depth = 0; depth <= 44; depth += 4) {
            const uint64_t width = 1ull << (42 - std::min(depth, 42u));
            // put an endpoint on +-R and on a midpoint, both signs
            for (int64_t target : {R, -R, R - 1, -R + 1, ((int64_t)3 << np.lattice_shift) / 2}) {
                for (bool negative : {false, true}) {
                    const uint64_t k = 0;
                    for (uint64_t pick : {0ull, 1ull, 2ull}) {
                        const uint64_t prefix = depth == 0 ? 0 : pick;
                        const int64_t near_end = (int64_t)(prefix * width);
                        const int64_t c = negative ? target + near_end : target - near_end;
                        if (c > R || c < -R) continue;
                        check_interval(np, rp, c, k, prefix, depth, negative, &resolved, &unresolved);
                    }
                }
            }
        }
    }
    expect(resolved > 100000 && unresolved > 10000, "interval: both outcomes are exercised");
    std::printf("interval: resolved=%llu unresolved=%llu\n",
                (unsigned long long)resolved, (unsigned long long)unresolved);
}

// ---------------------------------------------------------------- f32
void f32_tests() {
    uint64_t wide = 0;
    for (int n = 0; n < 4000; ++n) {
        const float a = pick_multiplier();
        const double clip = pick_clip(a);
        const uint32_t p = PRECISIONS[urand(sizeof(PRECISIONS) / sizeof(PRECISIONS[0]))];
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(a, clip, p, &np, &rp)) continue;
        const int64_t top = np.clip_release;
        for (int m = 0; m < 200; ++m) {
            int64_t i;
            switch (urand(5)) {
                case 0: i = (int64_t)urand((uint64_t)top + 1); break;
                case 1: i = top; break;
                case 2: { const uint32_t b = (uint32_t)urand(63); i = std::min<int64_t>(top, (int64_t)1 << b) - (int64_t)urand(2); break; }
                case 3: {   // ties: m_a i exactly halfway between binary32 neighbours
                    const uint32_t extra = 1 + (uint32_t)urand(30);
                    i = std::min<int64_t>(top, ((int64_t)(rng() >> 40) << extra) | ((int64_t)1 << (extra - 1)));
                    break;
                }
                default: i = (int64_t)urand(1u << 12);
            }
            if (i < 0) i = 0;
            if (urand(2)) i = -i;
            float s = 0, r = 0;
            const bool ok_s = rg::normalized_index_to_f32(np, i, &s);
            const bool ok_r = reference::to_f32(rp, i, &r);
            expect(ok_s && ok_r, "f32: every index up to the clip index converts");
            expect(std::memcmp(&s, &r, 4) == 0, "f32: binary32 equals the hand-assembled reference");
            if (((unsigned __int128)(i < 0 ? -i : i) * np.scale_mantissa) >> 64) ++wide;
        }
    }
    expect(wide > 1000, "f32: the 128-bit product path is exercised");

    // Sticky: m_a i = X 2^L + 2^(L-1) + d, X even, 0 < d < 2^sh, sh = bitlen - 64
    // the bits the 64-bit normalization drops. Without them the product looks
    // exactly halfway and ties to even (down); its true value rounds up.
    uint64_t sticky = 0;
    for (int n = 0; n < 2000000 && sticky < 2000; ++n) {
        const uint32_t m_a = (1u << 23) | (uint32_t)urand(1u << 23);
        const float a = std::ldexp((float)m_a, -23);
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(a, 1.0, 41, &np, &rp)) { expect(false, "f32: sticky profile"); return; }
        const uint32_t len = 65 + (uint32_t)urand(20);          // product bit length 65..84
        const uint32_t L = len - 24;
        const unsigned __int128 X = ((unsigned __int128)(1u << 23) | (urand(1u << 23) & ~1ull));
        const unsigned __int128 target = (X << L) | ((unsigned __int128)1 << (L - 1));
        const unsigned __int128 i = target / m_a + 1;
        const unsigned __int128 d = i * m_a - target;
        if (d == 0 || d >= ((unsigned __int128)1 << (len - 64))) continue;
        ++sticky;
        float s = 0, r = 0;
        expect(rg::normalized_index_to_f32(np, (int64_t)i, &s) && reference::to_f32(rp, (i128)i, &r) &&
                   std::memcmp(&s, &r, 4) == 0, "f32: sticky bits decide a near-tie");
    }
    expect(sticky >= 2000, "f32: sticky near-ties are exercised");

    // The normal-range edge: a = 2^-85, p = 41 puts index 1 at exactly 2^-126.
    rg::NormalizedProfile np;
    float v = 0;
    expect(rg::normalized_profile_new(std::ldexp(1.0f, -85), std::ldexp(1.0, -80), 41, &np) &&
               rg::normalized_index_to_f32(np, 1, &v) && v == std::ldexp(1.0f, -126),
           "f32: the smallest normal release is admitted");
    expect(!rg::normalized_profile_new(std::ldexp(1.0f, -86), std::ldexp(1.0, -80), 41, &np),
           "f32: one binade lower is rejected");
}

// ---------------------------------------------------------------- tape
uint64_t bits_now(const rg::NativeEntropy& e) {
    return 128 * e.counter - e.available - (e.has_cache ? 64 : 0);
}

void tape_case(const rg::EntropySchedule& schedule, float a, double clip, uint32_t p,
               double mu, uint64_t slots, uint64_t* max_bits) {
    rg::NormalizedProfile np; reference::Profile rp;
    if (beyond_support(a, clip)) {
        expect(!rg::normalized_profile_new(a, clip, p, &np), "tape: a clip beyond a K / 2 is rejected");
        return;
    }
    if (!make_both(a, clip, p, &np, &rp)) { expect(false, "tape: profile"); return; }
    for (uint64_t slot = 0; slot < slots; ++slot) {
        rg::NativeEntropy producer;
        rg::entropy_init(producer, schedule, slot);
        rg::AcceptedTrace trace;
        if (!replay_trace(producer, &trace)) {
            expect(false, "tape: producer");
            return;
        }
        rg::NativeEntropy e = rg::entropy_resume_from_tail(schedule, slot, rg::trace_tail(trace));
        float shipped = 0;
        const uint64_t before = bits_now(e);
        const rg::CertResult res = rg::finalize_normalized(np, rg::trace_k(trace),
                                                           rg::trace_prefix(trace), mu, e, &shipped);
        const uint64_t used = bits_now(e) - before;
        expect(res == rg::CERT_OUTPUT, "tape: finalization completes");
        const uint32_t depth = rg::packed_depth(rg::trace_prefix(trace));
        const uint64_t budget = depth >= 44 ? 1 : 1 + (44 - depth);
        expect(used <= budget, "tape: bits drawn within 1 + (44 - depth)");
        if (used > *max_bits) *max_bits = used;

        rg::NativeEntropy r = rg::entropy_resume_from_tail(schedule, slot, rg::trace_tail(trace));
        float reference = 0;
        expect(reference::finalize(rp, rg::trace_k(trace),
                                rg::packed_prefix(rg::trace_prefix(trace)), depth, mu, r,
                                &reference),
               "tape: reference completes");
        expect(std::memcmp(&shipped, &reference, 4) == 0, "tape: release equals the eager reference");
    }
}

void tape_tests(uint64_t seed) {
    const rg::EntropySchedule schedule =
        rg::test_schedule(seed + 0);
    uint64_t max_bits = 0;
    struct W { float a; double clip, mu; };
    const float sigma1 = 1.1774101f;
    const W workloads[] = {
        {sigma1, 1e5, 1.0},                 // standard
        {sigma1, 5e5, 4e5},                 // large center
        {sigma1, 1.0, 1.0},                 // clipping boundary
        {7.0644605e7f, 1e13, 1e13},         // huge scale, center on the clip
        {sigma1, 1e5, -3.25},
        {1.0f, 1e5, 0.0},                   // power of two
        {0.37f, 0.5, -0.49},
    };
    for (const W& w : workloads)
        for (uint32_t p : PRECISIONS) tape_case(schedule, w.a, w.clip, p, w.mu, 400, &max_bits);
    // random profiles and centers
    for (int n = 0; n < 300; ++n) {
        const float a = pick_multiplier();
        const double clip = pick_clip(a);
        const double mu = clip * (2.4 * std::ldexp((double)(rng() >> 11), -53) - 1.2);
        tape_case(schedule, a, clip, PRECISIONS[urand(10)], mu, 64, &max_bits);
    }
    std::printf("tape: max finalizer bits drawn=%llu\n", (unsigned long long)max_bits);
}

// ---------------------------------------------------------------- extremes
void extreme_tests() {
    // largest support: a = 1, clip = K_MAX / 2, so R = 2^41 K_MAX, p = 41
    for (uint32_t p : {1u, 11u, 23u, 41u}) {
        rg::NormalizedProfile np; reference::Profile rp;
        if (!make_both(1.0f, (double)rg::NATIVE_SAMPLER_K_MAX / 2.0, p, &np, &rp)) {   // the largest support
            expect(false, "extremes: profile");
            continue;
        }
        expect(np.clip_cells == (int64_t)(rg::NATIVE_SAMPLER_K_MAX << 41), "extremes: R = 2^41 K");
        uint64_t resolved = 0, unresolved = 0;
        for (int64_t c : {np.clip_cells, -np.clip_cells, (int64_t)0})
            for (bool negative : {false, true})
                for (uint32_t depth : {0u, 8u, 40u, 44u, 60u})
                    for (uint64_t prefix : {0ull, ~0ull})
                        check_interval(np, rp, c, rg::NATIVE_SAMPLER_K_MAX,
                                       depth == 0 ? 0 : prefix >> (64 - depth), depth, negative,
                                       &resolved, &unresolved);
        // the largest-magnitude release converts
        float v, w;
        expect(rg::normalized_index_to_f32(np, -np.clip_release, &v) &&
               reference::to_f32(rp, -np.clip_release, &w) && std::memcmp(&v, &w, 4) == 0,
               "extremes: clip release converts");
    }
    // a rejected trace shell cannot reach the arithmetic
    rg::NormalizedProfile np;
    rg::normalized_profile_new(1.0f, 10.0, 11, &np);
    rg::NativeEntropy e{};
    float out;
    expect(rg::finalize_normalized(np, rg::NATIVE_SAMPLER_K_MAX + 1, rg::packed_new(), 0.0, e, &out) ==
               rg::CERT_STATIC_RESOURCE_LIMIT, "extremes: k > K_MAX refused");
    expect(rg::finalize_normalized(np, 0, rg::packed_new(), NAN, e, &out) ==
               rg::CERT_STATIC_RESOURCE_LIMIT, "extremes: NaN center refused");
}

// K1's optimized run scanner must consume the same bits as coin-by-coin
// scanning, including partial words and runs cut at a public limit.
void shell_tests(uint64_t seed) {
    auto schedule = rg::test_schedule(seed + 5);
    for (uint64_t slot = 0; slot < 4096; ++slot) {
        auto fast = rg::make_entropy(schedule, slot);
        auto slow = fast;
        const uint32_t leading = uint32_t(slot % 128);
        rg::draw_bits(fast, leading % 64);
        rg::draw_bits(slow, leading % 64);
        const uint64_t cap = 1 + slot % 80;
        bool terminated = false;
        uint64_t expected = 0;
        while (expected < cap && rg::coin(slow)) ++expected;
        const uint64_t actual = rg::draw_ones_run(fast, cap, &terminated);
        expect(actual == expected && terminated == (expected < cap) &&
            fast.counter == slow.counter && fast.available == slow.available &&
            fast.bits == slow.bits && fast.has_cache == slow.has_cache,
            "K1 run consumes exactly the reference bits");
    }
    // Explicit long runs crossing a 64-bit boundary. The supplied cache is
    // the next half-word, so no random stream is consulted for these cases.
    for (uint64_t n = 0; n < 128; ++n) {
        auto e = rg::make_entropy(schedule, 0);
        e.bits = n >= 64 ? ~0ull : (1ull << n) - 1;
        e.available = 64;
        e.cache = n >= 64 ? (1ull << (n - 64)) - 1 : 0;
        e.has_cache = true;
        e.counter = 1;
        uint64_t k = 0;
        const bool accepted = rg::sample_k_binary_run_once(e, &k);
        uint64_t root = 0;
        while ((root + 1) * (root + 1) <= n) ++root;
        const bool square = root * root == n;
        expect(accepted == square && (!accepted || k == root),
               "K1 accepts exactly terminated square runs");
        expect(128 * e.counter - e.available - (e.has_cache ? 64 : 0) == n + 1,
               "K1 consumes exactly the run and its terminating zero");
    }
    rg::entropy_schedule_clear(schedule);
}

// ---------------------------------------------------------------- bounded
// At most M complete proposals. Exact properties on test tapes:
//   - a slot that succeeds within m proposals succeeds within m + 1 with the
//     same (k, prefix) and the same stream position (the cap only truncates);
//   - the failure rate at m is (1 - s)^m with s ~ 0.532, the per-proposal
//     acceptance (a statistical check of the counting, not of the law);
//   - a counter beyond 32 bits survives the packed trace.
void bounded_tests(uint64_t seed) {
    const rg::EntropySchedule schedule =
        rg::test_schedule(seed + 2);
    constexpr uint32_t SLOTS = 40000, CAPS = 6;
    uint32_t failures_at[CAPS + 1] = {};
    for (uint32_t slot = 0; slot < SLOTS; ++slot) {
        rg::NativeEntropy ref;
        rg::entropy_init(ref, schedule, slot);
        rg::AcceptedTrace full;
        expect(replay_trace(ref, &full),
               "bounded: full-cap replay succeeds on this test tape");
        bool succeeded = false;
        for (uint32_t m = 1; m <= CAPS; ++m) {
            rg::NativeEntropy e;
            rg::entropy_init(e, schedule, slot);
            rg::AcceptedTrace t;
            const bool ok = replay_trace(e, &t, m);
            if (succeeded) expect(ok, "bounded: success is monotone in the cap");
            if (ok) {
                expect(std::memcmp(&t, &full, sizeof(t)) == 0 && e.counter == ref.counter &&
                           e.available == ref.available,
                       "bounded: a success is the full-cap transcript, bit for bit");
            } else {
                ++failures_at[m];
            }
            succeeded = ok;
        }
    }
    for (uint32_t m = 1; m <= 3; ++m) {
        const double rate = (double)failures_at[m] / SLOTS;
        const double expected = std::pow(1.0 - 0.5322, (double)m);   // s from the K2 law, +-1 %
        expect(std::fabs(rate - expected) < 6.0 * std::sqrt(expected / SLOTS) + 0.01 * expected,
               "bounded: failure rate (1 - s)^m");
        std::printf("bounded: m=%u failure rate %.4f (expected ~%.4f)\n", m, rate, expected);
    }
    // the packed counter
    rg::EntropyTail64 tail{0x0123456789abcdefull, rg::TRACE_COUNTER_LIMIT - 1, 37};
    rg::AcceptedTrace packed;
    expect(rg::trace_pack(rg::NATIVE_SAMPLER_K_MAX, rg::PackedUniform60{0x5a5}, tail, &packed) &&
               rg::trace_tail(packed).next_counter == tail.next_counter &&
               rg::trace_k(packed) == rg::NATIVE_SAMPLER_K_MAX &&
               rg::trace_count(packed) == 37,
           "bounded: the largest packable counter round-trips");
    tail.next_counter = rg::TRACE_COUNTER_LIMIT;
    expect(!rg::trace_pack(0, rg::PackedUniform60{0}, tail, &packed),
           "bounded: a counter beyond the field fails closed");
    std::printf("bounded: K=%llu M=%u worst-case proposal bits=%llu\n",
                (unsigned long long)rg::NATIVE_SAMPLER_K_MAX, rg::MAX_ATTEMPTS,
                (unsigned long long)rg::K2_PROPOSAL_MAX_BITS);
}

}  // namespace

int main() {
    constexpr uint64_t seed = 20261215;
    profile_tests();
    center_tests();
    interval_tests();
    f32_tests();
    extreme_tests();
    tape_tests(seed);
    shell_tests(seed);
    bounded_tests(seed);
    std::printf("normalized check: %llu checks, %d failures\n", (unsigned long long)checks, failures);
    return failures == 0 ? 0 : 1;
}
