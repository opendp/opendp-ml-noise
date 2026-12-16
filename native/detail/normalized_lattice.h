// Exact normalized-lattice release. See docs/PRIVACY.md, sections 3 and 6.
#pragma once
#include "sampler.h"
#include <cmath>
#include <limits>

namespace rg {

enum CertResult : int { CERT_OUTPUT = 0, CERT_STATIC_RESOURCE_LIMIT = 1 };

struct NormalizedProfile {
    double clip;             // the public clip as given; mu is clamped to it first
    double inv_grid;         // fl(2^q / a)
    int64_t clip_cells;      // R = floor(clip / g), the clip radius on the center grid
    int64_t clip_release;    // RN_even(R / 2^t): the index of every clipped value
    uint32_t scale_mantissa; // m_a, 2^23 <= m_a < 2^24
    int32_t out_exponent;    // e_a - p: a release is RN_f32(m_a i) 2^(e_a - p)
    uint32_t lattice_shift;  // t = q - p
    uint32_t start_depth;
    bool ok;
};

RG_HD bool normalized_index_to_f32(const NormalizedProfile& np, int64_t index, float* out) {
    if (index == 0) { *out = 0.0f; return true; }
    const bool negative = index < 0;
    const uint64_t mag = negative ? (uint64_t)0 - (uint64_t)index : (uint64_t)index;
#if defined(__CUDA_ARCH__)
    const uint64_t hi = __umul64hi(mag, (uint64_t)np.scale_mantissa);
#else
    const uint64_t hi = (uint64_t)(((unsigned __int128)mag * np.scale_mantissa) >> 64);
#endif
    const uint64_t lo = mag * (uint64_t)np.scale_mantissa;
    uint64_t v = lo;
    int32_t shift = 0;
    if (hi != 0) {
        // Normalize the 128-bit product to its top 64 bits and jam the lost
        // bits into bit 0. binary32 rounds at bit 40 of v (v >= 2^63), so a
        // sticky bit at 0 decides exactly what the discarded bits would have.
        const uint32_t sh = 64u - clz64(hi);
        v = (hi << (64u - sh)) | (lo >> sh) | ((lo & ((1ull << sh) - 1ull)) != 0 ? 1ull : 0ull);
        shift = (int32_t)sh;
    }
#if defined(__CUDA_ARCH__)
    const float f = __ull2float_rn((unsigned long long)v);
#else
    const float f = (float)v;   // IEEE RN-even (default rounding mode)
#endif
    const int32_t scale = np.out_exponent + shift;
    const uint32_t bits = f32_to_bits(f);
    const int32_t biased = (int32_t)((bits >> 23) & 0xFFu) + scale;
    if (biased < 1 || biased > 254) return false;   // excluded by the profile
    const uint32_t scaled = bits + ((uint32_t)scale << 23);
    *out = f32_from_bits(negative ? (scaled | 0x80000000u) : scaled);
    return true;
}

RG_HD uint32_t normalized_start_depth(uint32_t precision) {
    // Round p+2 upward to a nibble, then add the retained four-bit guard.
    const uint32_t d = ((precision + 2 + 3) / 4) * 4 + 4;
    return d > NORMALIZED_MAX_DEPTH ? NORMALIZED_MAX_DEPTH : d;
}

// Host-only scale normalization. The caller supplies positive finite sigma
// in round-to-nearest mode. Round the product upward, then round upward
// again to binary32; normalized_profile_new checks the normal range.
inline bool binary_multiplier_from_requested_scale(double sigma, float* out) {
    constexpr uint64_t SQRT_2_LN2_UP_BITS = 0x3FF2D6ABE44AFC44ull;
    const double product = sigma * f64_from_bits(SQRT_2_LN2_UP_BITS);
    if (!std::isfinite(product)) return false;
    const double target = std::nextafter(product, std::numeric_limits<double>::infinity());
    if (target > double(std::numeric_limits<float>::max())) return false;
    float snapped = static_cast<float>(target);
    if (double(snapped) < target)
        snapped = std::nextafter(snapped, std::numeric_limits<float>::infinity());
    *out = snapped;
    return true;
}

// The launch profile, from public parameters only. Host-side: exact integer
// arithmetic for the clip radius, one IEEE division for the reciprocal.
inline bool normalized_profile_new(float a, double clip, uint32_t precision,
                                   NormalizedProfile* out) {
    *out = NormalizedProfile{};
    const uint32_t a_bits = f32_to_bits(a);
    const uint32_t a_exp = (a_bits >> 23) & 0xFFu;
    if ((a_bits >> 31) != 0 || a_exp == 0 || a_exp == 0xFFu) return false;   // positive normal
    if (precision < 1u || precision >= NORMALIZED_GRID_BITS) return false;   // t >= 1
    if (!(clip >= 0.0) || !f64_is_finite(clip)) return false;
    const uint64_t m_a = (uint64_t)((a_bits & 0x7FFFFFu) | 0x800000u);
    const int32_t e_a = (int32_t)a_exp - 150;

    // R = floor(clip 2^q / a) = floor(M_c 2^(E_c + q - e_a) / m_a), clip = M_c 2^E_c.
    // floor(floor(x / 2^s) / m) = floor(x / (2^s m)), so a right shift first is exact.
    int exp2 = 0;
    const double frac = std::frexp(clip, &exp2);   // clip = frac 2^exp2, 0.5 <= frac < 1
    const uint64_t m_c = (uint64_t)std::ldexp(frac, 53);
    const int32_t sh = exp2 - 53 + (int32_t)NORMALIZED_GRID_BITS - e_a;
    unsigned __int128 num = m_c;
    if (clip == 0.0) num = 0;
    else if (sh >= 0) {
        if (sh > 70) return false;               // far beyond the support condition
        num <<= sh;
    } else {
        num = (-sh >= 128) ? 0 : (num >> -sh);
    }
    const unsigned __int128 r = num / m_a;
    // Support: 2R <= 2^q K_MAX, i.e. clip_R <= a K_MAX / 2. Also R < 2^61.
    if (2 * r > ((unsigned __int128)NATIVE_SAMPLER_K_MAX << NORMALIZED_GRID_BITS)) return false;
    const int64_t R = (int64_t)r;

    const uint32_t t = NORMALIZED_GRID_BITS - precision;
    const int64_t half = (int64_t)1 << (t - 1u);
    int64_t c_rel = (R + half) >> t;
    if (((R + half) & (((int64_t)1 << t) - 1)) == 0 && (c_rel & 1)) c_rel -= 1;   // ties to even

    out->clip = clip;
    out->inv_grid = std::ldexp(1.0, (int)NORMALIZED_GRID_BITS) / (double)a;
    out->clip_cells = R;
    out->clip_release = c_rel;
    out->scale_mantissa = (uint32_t)m_a;
    out->out_exponent = e_a - (int32_t)precision;
    out->lattice_shift = t;
    out->start_depth = normalized_start_depth(precision);
    // Every nonzero release must be a normal binary32: the extreme magnitudes
    // are index 1 and the clip index, and the conversion is monotone in |i|.
    float probe;
    if (R != 0 && (!normalized_index_to_f32(*out, 1, &probe) ||
                   !normalized_index_to_f32(*out, c_rel == 0 ? 1 : c_rel, &probe)))
        return false;
    out->ok = true;
    return true;
}

RG_HD int64_t normalized_center(const NormalizedProfile& np, double mu) {
    const double m = fmin(fmax(mu, -np.clip), np.clip);
    const double x = m * np.inv_grid;   // |x| < 2^62 by the support and relative-error bounds
#if defined(__CUDA_ARCH__)
    int64_t c = (int64_t)__double2ll_rn(x);
#else
    int64_t c = (int64_t)nearbyint(x);   // RN-even under the default mode
#endif
    if (c > np.clip_cells) c = np.clip_cells;
    if (c < -np.clip_cells) c = -np.clip_cells;
    return c;
}

// The index range of the lazy interval at its current depth. Returns true
// iff the range is one index (*index). At depth >= q it always is.
RG_HD bool normalized_resolve(const NormalizedProfile& np, int64_t center, uint64_t k,
                              uint64_t prefix, uint32_t depth, bool negative,
                              int64_t* index) {
    if (depth > NORMALIZED_GRID_BITS) {
        prefix >>= depth - NORMALIZED_GRID_BITS;
        depth = NORMALIZED_GRID_BITS;
    }
    const uint32_t s = NORMALIZED_GRID_BITS - depth;
    const int64_t near_end = (int64_t)((k << NORMALIZED_GRID_BITS) + (prefix << s));
    const int64_t far_end = near_end + ((int64_t)1 << s);
    const int64_t lo = negative ? center - far_end : center + near_end;
    const int64_t hi = negative ? center - near_end : center + far_end;
    const int64_t R = np.clip_cells;
    const uint32_t t = np.lattice_shift;
    const int64_t half = (int64_t)1 << (t - 1u);
    // Open endpoints: just above lo rounds as floor((lo + half) / 2^t) (a
    // midpoint's upper side rounds up), just below hi as floor((hi + half - 1)
    // / 2^t). Beyond the clip the value is the attained point +-R.
    const int64_t i_lo = lo < -R ? -np.clip_release
                       : lo >= R ? np.clip_release
                                 : (lo + half) >> t;
    const int64_t i_hi = hi > R ? np.clip_release
                       : hi <= -R ? -np.clip_release
                                  : (hi + half - 1) >> t;
    *index = i_lo;
    return i_lo == i_hi;
}

// Draws: one sign bit, then whole nibbles of U up to the first depth that
// resolves -- at most 1 + (NORMALIZED_MAX_DEPTH - depth) bits, 37 from a
// depth-8 prefix. The accepted prefix is never discarded or redrawn.
RG_HD CertResult finalize_normalized(const NormalizedProfile& np, uint64_t k,
                                     PackedUniform60 accepted, double mu,
                                     NativeEntropy& e, float* out) {
    if (!np.ok || !f64_is_finite(mu) || k > NATIVE_SAMPLER_K_MAX)
        return CERT_STATIC_RESOURCE_LIMIT;
    if (np.clip_cells == 0) { *out = 0.0f; return CERT_OUTPUT; }
    const int64_t center = normalized_center(np, mu);
    const bool negative = coin(e);
    uint64_t prefix = packed_prefix(accepted);
    uint32_t depth = packed_depth(accepted);
    while (depth < np.start_depth) {
        prefix = (prefix << NATIVE_UNIFORM_REFINE_BITS) | draw_bits(e, NATIVE_UNIFORM_REFINE_BITS);
        depth += NATIVE_UNIFORM_REFINE_BITS;
    }
    int64_t index;
    while (!normalized_resolve(np, center, k, prefix, depth, negative, &index)) {
        prefix = (prefix << NATIVE_UNIFORM_REFINE_BITS) | draw_bits(e, NATIVE_UNIFORM_REFINE_BITS);
        depth += NATIVE_UNIFORM_REFINE_BITS;
    }
    if (!entropy_ok(e)) return CERT_STATIC_RESOURCE_LIMIT;
    float value;
    if (!normalized_index_to_f32(np, index, &value)) return CERT_STATIC_RESOURCE_LIMIT;
    *out = value;
    return CERT_OUTPUT;
}

} // namespace rg
