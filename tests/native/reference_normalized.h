// Independent host reference for normalized-lattice release.
//
// Written as a second opinion, not a refactor: no shift trick, one-sided
// limit, sticky jam or hardware division of the shipped path is reused.
//   - the clip radius R by binary search on an exact rational comparison;
//   - fl(2^q / a) by long division and explicit round-half-even;
//   - fl(mu * fl(2^q / a)) from the exact 106-bit mantissa product;
//   - the index EAGERLY, from all q bits of U, at the midpoint of the open
//     unit interval in doubled coordinates (an odd number, never a tie except
//     at the attained clip point, which is even);
//   - binary32 by explicit significand rounding and field assembly.
#pragma once

#include <cmath>
#include <cstdint>
#include <cstring>

#include "entropy.h"

namespace reference {

using u128 = unsigned __int128;
using i128 = __int128;
constexpr uint32_t Q = 42;

inline uint32_t bitlen(u128 v) {
    uint32_t n = 0;
    while (v != 0) { v >>= 1; ++n; }
    return n;
}

// round-half-even of v / 2^s, s >= 0
inline u128 rn_shift(u128 v, uint32_t s) {
    if (s == 0) return v;
    if (s >= 128) return 0;
    const u128 q = v >> s;
    const u128 r = v - (q << s);
    const u128 half = (u128)1 << (s - 1);
    if (r > half || (r == half && (q & 1) != 0)) return q + 1;
    return q;
}

// round-half-even of v / 2^s for signed v (symmetric)
inline i128 rn_shift_signed(i128 v, uint32_t s) {
    return v < 0 ? -(i128)rn_shift((u128)(-v), s) : (i128)rn_shift((u128)v, s);
}

struct Decomposed { uint64_t mant; int32_t exp; };   // value = mant 2^exp, exact
inline Decomposed decompose(double x) {               // x >= 0 finite
    if (x == 0.0) return {0, 0};
    int e = 0;
    const double f = std::frexp(x, &e);
    return {(uint64_t)std::ldexp(f, 53), e - 53};
}

struct Profile {
    uint64_t m_a; int32_t e_a; uint32_t p; double clip;
    i128 R; double inv_grid; i128 clip_release;
};

// Largest n with n a 2^-Q <= clip, i.e. n m_a 2^(e_a - Q) <= M_c 2^E_c.
inline i128 clip_radius(uint64_t m_a, int32_t e_a, double clip) {
    const Decomposed c = decompose(clip);
    if (c.mant == 0) return 0;
    auto fits = [&](u128 n) {   // n m_a 2^s <= M_c, s = e_a - Q - E_c; n m_a < 2^88
        const int32_t s = e_a - (int32_t)Q - c.exp;
        const u128 lhs = n * m_a;
        if (s >= 0) return s >= 40 ? lhs == 0 : (lhs << s) <= (u128)c.mant;
        const uint32_t ns = (uint32_t)(-s);
        return ns >= 75 ? true : lhs <= ((u128)c.mant << ns);
    };
    u128 lo = 0, hi = (u128)1 << 64;   // fits(lo), !fits(hi) for every eligible profile
    while (hi - lo > 1) {
        const u128 mid = lo + (hi - lo) / 2;
        if (fits(mid)) lo = mid; else hi = mid;
    }
    return (i128)lo;
}

// fl(2^Q / a) = fl(2^(Q - e_a) / m_a) by long division, ties to even.
inline double inv_grid(uint64_t m_a, int32_t e_a) {
    const uint32_t B = 84;                       // quotient of 2^84 / m_a has 61..62 bits
    const u128 num = (u128)1 << B;
    const u128 quo = num / m_a;
    const bool inexact = (num % m_a) != 0;
    const uint32_t nb = bitlen(quo);
    const uint32_t drop = nb - 53;
    u128 kept = quo >> drop;
    const u128 rem = quo - (kept << drop);
    const u128 half = (u128)1 << (drop - 1);
    if (rem > half || (rem == half && (inexact || (kept & 1) != 0))) kept += 1;
    return std::ldexp((double)(uint64_t)kept, (int)drop + (int)Q - e_a - (int)B);
}

inline bool make_profile(float a, double clip, uint32_t p, Profile* out) {
    if (!(a > 0.0f) || !std::isfinite(a) || !std::isnormal(a)) return false;
    if (p < 1 || p >= Q) return false;
    int e = 0;
    const float f = std::frexp(a, &e);           // a = f 2^e, f in [0.5, 1)
    out->m_a = (uint64_t)std::ldexp((double)f, 24);
    out->e_a = e - 24;
    out->p = p;
    out->clip = clip;
    out->R = clip_radius(out->m_a, out->e_a, clip);
    out->inv_grid = inv_grid(out->m_a, out->e_a);
    out->clip_release = rn_shift((u128)out->R, Q - p);
    return true;
}

// RN_int(fl(clamp(mu) * inv_grid)) clamped to +-R, from the exact product.
inline i128 center(const Profile& p, double mu) {
    double m = mu;
    if (m > p.clip) m = p.clip;
    if (m < -p.clip) m = -p.clip;
    const bool neg = m < 0;
    const Decomposed x = decompose(neg ? -m : m);
    const Decomposed r = decompose(p.inv_grid);
    if (x.mant == 0) return 0;
    u128 prod = (u128)x.mant * r.mant;            // exact, < 2^106
    int32_t e = x.exp + r.exp;
    const uint32_t nb = bitlen(prod);
    if (nb > 53) {                               // fl(): round to 53 significant bits
        prod = rn_shift(prod, nb - 53);
        e += (int32_t)(nb - 53);
    }
    if (e + (int32_t)bitlen(prod) < -1000) return 0;   // |x| < 2^-1000: subnormal range, C = 0
    i128 c;
    if (e >= 0) c = (i128)(prod << e);
    else c = (i128)rn_shift(prod, (uint32_t)(-e));
    if (neg) c = -c;
    if (c > p.R) c = p.R;
    if (c < -p.R) c = -p.R;
    return c;
}

// The index of the open unit interval C + S(2^Q k + j + (0,1)): its midpoint,
// doubled, is odd; clamp to +-2R and round by 2^(t+1).
inline i128 index_of(const Profile& p, i128 c, uint64_t k, uint64_t j, bool negative) {
    const i128 s = negative ? -1 : 1;
    i128 v2 = 2 * (c + s * (((i128)k << Q) + (i128)j)) + s;
    if (v2 > 2 * p.R) v2 = 2 * p.R;
    if (v2 < -2 * p.R) v2 = -2 * p.R;
    return rn_shift_signed(v2, Q - p.p + 1);
}

// RN_f32(m_a i 2^(e_a - p)), assembled by hand. False outside the normal range.
inline bool to_f32(const Profile& p, i128 index, float* out) {
    if (index == 0) { *out = 0.0f; return true; }
    const bool neg = index < 0;
    u128 prod = (u128)(neg ? -index : index) * p.m_a;
    int32_t e = p.e_a - (int32_t)p.p;
    uint32_t nb = bitlen(prod);
    if (nb > 24) {
        prod = rn_shift(prod, nb - 24);
        e += (int32_t)(nb - 24);
        if (bitlen(prod) == 25) { prod >>= 1; e += 1; }   // carry out of the significand
    } else {
        e -= (int32_t)(24 - nb);
        prod <<= (24 - nb);
    }
    // value = prod 2^e with 2^23 <= prod < 2^24: unbiased exponent e + 23
    const int32_t biased = e + 23 + 127;
    if (biased < 1 || biased > 254) return false;
    const uint32_t bits = ((uint32_t)neg << 31) | ((uint32_t)biased << 23) |
                          ((uint32_t)prod & 0x7FFFFFu);
    std::memcpy(out, &bits, 4);
    return true;
}

// Eager finalization on a stream: sign, then nibbles to depth >= Q, then
// the first Q bits of U. Reads at least as many bits as the lazy finalizer,
// in the same order, so it sees the same sign and the same prefix.
inline bool finalize(const Profile& p, uint64_t k, uint64_t prefix, uint32_t depth,
                     double mu, rg::NativeEntropy& e, float* out, i128* index_out = nullptr) {
    if (p.R == 0) { *out = 0.0f; if (index_out) *index_out = 0; return true; }
    const i128 c = center(p, mu);
    const bool negative = rg::coin(e);
    while (depth < Q) {
        prefix = (prefix << 4) | rg::draw_bits(e, 4);
        depth += 4;
    }
    const uint64_t j = prefix >> (depth - Q);
    const i128 idx = index_of(p, c, k, j, negative);
    if (index_out) *index_out = idx;
    return rg::entropy_ok(e) && to_f32(p, idx, out);
}

} // namespace reference
