// Exact bounded fractional acceptance for the binary Gaussian sampler.
// The table classifies prefixes conservatively; unresolved cases evaluate
// the same dyadic threshold without redrawing U or V. See docs/K2-LAW.md.
#pragma once
#include "packed_uniform.h"
#include "k2_tables.h"

namespace rg {

static_assert(K2_TABLE_SHELLS == 4 && K2_P == NATIVE_COMPARISON_MAX_BITS);
static_assert(K2_TABLE_B == K2_TABLE_PREFIX_BITS && K2_TABLE_PREFIX_BITS == 8 && K2_TABLE_C == 16, "filter code assumes (b, c) = (8, 16)");

RG_HD uint64_t k2_chunk(uint32_t t, uint32_t d) {
#if defined(__CUDA_ARCH__)
    return __ldg(&K2_POW2_CHUNK_DEV[t][d]);
#else
    return K2_POW2_CHUNK_HOST[t][d];
#endif
}

RG_HD uint32_t k2_table_entry(uint64_t k, uint32_t j) {
#if defined(__CUDA_ARCH__)
    return __ldg(&K2_TABLE_DEV[k][j]);
#else
    return K2_TABLE_HOST[k][j];
#endif
}

RG_HD void k2_mul_wide(uint64_t a, uint64_t b, uint64_t* hi, uint64_t* lo) {
#if defined(__CUDA_ARCH__)
    *hi = __umul64hi(a, b);
    *lo = a * b;
#else
    const unsigned __int128 p = (unsigned __int128)a * b;
    *hi = (uint64_t)(p >> 64);
    *lo = (uint64_t)p;
#endif
}

// E(r48) ~ 2^63 2^-(r48 / 2^48). Twelve nibbles of r, most significant first;
// nibble d at position t multiplies by floor(2^64 2^-(d 16^-(t+1))) or one below, and rounds
// down; a zero nibble is the exact identity. docs/K2-LAW.md proves
//     2^63 2^-r (1 - 2^-57) <= E <= 2^63 2^-r,   2^62 < E <= 2^63,
// and that E is strictly decreasing in r48.
RG_HD uint64_t k2_pow2_neg(uint64_t r48) {
    uint64_t acc = 1ull << 63;
#pragma unroll
    for (uint32_t t = 0; t < K2_CHUNKS; ++t) {
        const uint32_t d = (uint32_t)(r48 >> (K2_Q - 4u * (t + 1u))) & 0xFu;
        if (d != 0) {
            uint64_t hi, lo;
            k2_mul_wide(acc, k2_chunk(t, d), &hi, &lo);
            acc = hi;
        }
    }
    return acc;
}

// x^ * 2^48 = ceil((2k m 2^60 + m^2) / 2^72) for m = j + 1 in [1, 2^60] and
// k <= K_MAX < 2^20, split as n = x^ >> 48 (< 2^22) and r48 = x^ mod 2^48.
// With A = 2km = A_hi 2^12 + A_lo:
//     x^ 2^48 = A_hi + ceil((A_lo 2^60 + m^2) / 2^72),
// and A_lo 2^60 + m^2 < 2^72 + 2^120 fits 128 bits. Every step is exact.
RG_HD void k2_exponent(uint64_t k, uint64_t m, uint64_t* n_out, uint64_t* r48_out) {
    uint64_t a_hi, a_lo;
    k2_mul_wide(2u * k, m, &a_hi, &a_lo);                  // A < 2^81
    const uint64_t ash_lo = (a_lo >> 12) | (a_hi << 52);   // A >> 12
    const uint64_t ash_hi = a_hi >> 12;
    const uint64_t frac12 = a_lo & 0xFFFull;               // A_lo

    uint64_t s_hi, s_lo;
    k2_mul_wide(m, m, &s_hi, &s_lo);                       // m^2 <= 2^120
    // N2 = A_lo 2^60 + m^2
    uint64_t n2_lo = s_lo + (frac12 << 60);
    uint64_t n2_hi = s_hi + (frac12 >> 4) + (n2_lo < s_lo ? 1u : 0u);
    // ceil(N2 / 2^72) = (N2 + 2^72 - 1) >> 72
    const uint64_t c_lo = n2_lo + ~0ull;
    const uint64_t c_hi = n2_hi + 0xFFull + (c_lo < n2_lo ? 1u : 0u);
    const uint64_t c2 = c_hi >> 8;                         // <= 2^48 + 1

    const uint64_t x_lo = ash_lo + c2;
    const uint64_t x_hi = ash_hi + (x_lo < c2 ? 1u : 0u);
    *n_out = (x_lo >> K2_Q) | (x_hi << (64u - K2_Q));
    *r48_out = x_lo & ((1ull << K2_Q) - 1ull);
}

// Bits [p, p + w) of the (n + 63)-bit threshold T = E, most significant first.
RG_HD uint64_t k2_threshold_bits(uint64_t n, uint64_t E, uint64_t p, uint32_t w) {
    const uint64_t s = n + 63u - p - w;                    // >= 0: p + w <= n + 63
    if (s >= 64u) return 0;
    return (E >> s) & ((1ull << w) - 1ull);
}

// Decide floor(V 2^(n+63)) < E exactly, given V's first `c_read` bits `v`
// (most significant first) and drawing the rest from `vs` a byte at a time.
// Terminates after at most n + 63 bits of V.
template <class VSource>
RG_HD bool k2_compare_v(VSource& vs, uint64_t n, uint64_t E, uint32_t v, uint32_t c_read) {
    const uint64_t L = n + 63u;
    if (c_read != 0) {
        const uint64_t t = k2_threshold_bits(n, E, 0, c_read);
        if (v < t) return true;
        if (v > t) return false;
    }
    uint64_t p = c_read;
    while (p < L) {
        const uint64_t left = L - p;
        const uint32_t w = left < 8u ? (uint32_t)left : 8u;
        const uint64_t t = k2_threshold_bits(n, E, p, w);
        const uint64_t b = vs(w);
        if (b < t) return true;
        if (b > t) return false;
        p += w;
    }
    return false;   // V's (n+63)-bit prefix equals E: floor(V 2^L) = E, not < E
}

// The production draw order is fixed: joint U8/V8 for table shells,
// optional V8, then U52 and the remaining V bits on the resolver path.
// Source is a bit stream, replaceable by a finite tape in conformance tests.
template <class Source>
RG_HD bool k2_accept_core(Source& bits, uint64_t k, PackedUniform60& x) {
    uint32_t u8, v = 0, c_read = 0;
    if (k < K2_TABLE_SHELLS) {
        const uint32_t w = uint32_t(bits(16));
        u8 = w & 0xFFu;
        const uint32_t v_hi = w >> 8;
        const uint32_t entry = k2_table_entry(k, u8);
        const uint32_t A = entry & 0xFFFFu;
        const uint32_t R1 = entry >> 16;
        if (v_hi < (A >> 8)) { x = packed_from_raw(u8, 2); return true; }
        if (v_hi > (R1 >> 8)) return false;
        const uint32_t v16 = (v_hi << 8) | uint32_t(bits(8));
        if (v16 < A) { x = packed_from_raw(u8, 2); return true; }
        if (v16 > R1) return false;
        v = v16;
        c_read = 16;
    } else {
        u8 = uint32_t(bits(8));
    }
    const uint64_t j = (uint64_t(u8) << 52) | bits(52);
    uint64_t n, r;
    k2_exponent(k, j + 1, &n, &r);
    if (!k2_compare_v(bits, n, k2_pow2_neg(r), v, c_read)) return false;
    x = packed_from_raw(j, 15);
    return true;
}

struct K2EntropyBits {
    NativeEntropy* e;
    RG_HD uint64_t operator()(uint32_t count) { return draw_bits(*e, count); }
};

RG_HD bool accept_fraction_k2(NativeEntropy& e, uint64_t k, PackedUniform60& x) {
    K2EntropyBits bits{&e};
    return k2_accept_core(bits, k, x);
}

}  // namespace rg
