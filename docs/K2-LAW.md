# K2 — the finite fractional-acceptance law

This document defines the exact fractional-acceptance law implemented by
`native/detail/k2_acceptance.h`. The vector release and its privacy theorem
are specified in [PRIVACY.md](PRIVACY.md).

## 1. Statement

The authoritative law is finite. A complete proposal returns shell k
with mass 2^-(k^2+1), for 0 <= k <= K=185362, or rejects with the
remaining mass. Given k, take a uniform integer J in [0,2^60).
Define the threshold using natural-number arithmetic:

    m = J + 1
    x = ceil((2 k m 2^60 + m^2) / 2^72)
    n = x div 2^48
    r48 = x mod 2^48
    acc_0 = 2^63
    for t = 1,...,12:
        d_t = (r48 div 2^(48-4t)) mod 16
        acc_t = acc_(t-1)                           if d_t = 0
                (acc_(t-1) C_t[d_t]) div 2^64       otherwise
    E = acc_12
    G_k(J) = E / 2^(n+63)

C_t[d] is the actual checked-in integer in native/detail/k2_tables.h.
The certificate guarantees it equals floor(2^64 2^(-d 16^-t)) or
one below for d>0. The acceptance probability is the exact rational
G_k(J). Equivalently take independent uniform V in [0,2^(n+63))
and accept iff V<E. The accepted outcome is (k,J); the first-success
law and release are defined in PRIVACY.md 1.3.

For valid k,J, 1 <= x <= (2k+1)2^48, so n <= 2k+1.
If n=0 then r48>0 and E<2^63 by L2; otherwise E<=2^63<2^(n+63).
Thus E fits the n+63-bit comparison. The finite law is defined
without real analysis, random-bit implementation details, or
variable-width machine integers.

For the analytic comparison only, put u_hi=m 2^-60,
x_hat=x 2^-48, r=r48 2^-48 and U=(J+W)2^-60 for an auxiliary
uniform W on [0,1). Let f_k(u)=2^-(2ku+u^2). The following lemmas
bound the exact rational acceptance probability.

## 2. Lemmas

**L1 (exponent).** `x(u) := 2ku + u²`. For `U` in cell `J`,
`0 ≤ x(u_hi) − x(U) ≤ (2k+2)·2^-60` and `0 ≤ x̂ − x(u_hi) < 2^-48`.
*Proof.* `x' = 2k + 2u ≤ 2k + 2` on `[0,1]` and `u_hi − U ≤ 2^-60`; the second
is the definition of rounding up. For `k ≤ K < 2^20`, `(2k+2)·2^-60 ≤ 2^-39`.

**L2 (E).** For every `r48`:
`2^63·2^-r·(1 − 2^-57) ≤ E(r) ≤ 2^63·2^-r`, `2^62 < E(r) ≤ 2^63`, `E(0) = 2^63`,
and `E` is strictly decreasing in `r48` (the latter is optional for
filter soundness).
*Proof.* Write `a_t = 2^-(d_t 16^-t)`. For a nonzero digit, the certified
factor satisfies `0 <= a_t - C_t[d_t]/2^64 < 2^-63`. The exact partial
product is at most `2^63`; substituting the factor loses less than one
integer unit, and flooring loses less than one more. Multiplication by
`a_t <= 1` cannot amplify a previous absolute shortfall. Inductively the
final shortfall from `2^63 2^-r` is less than 24 units, and it is
nonnegative. Since the exact product exceeds `2^62`, the relative
shortfall is less than `24 / 2^62 < 2^-57`.

For adjacent exponents the exact products differ by at least
`2^62 (2^(2^-48) - 1) >= 2^14 ln 2 > 24`, as does the gap between the
last exact product and `2^62`. Thus the computed products are strictly
decreasing and all exceed `2^62`. At zero no factors are applied.

`tests/test_k2_tables.py` checks all 180 nonidentity factors with
outward-rounded integer square-root enclosures.

**L3 (G).** `(1 − 2^-48)·f_k(u_hi) ≤ G_k(j) ≤ f_k(u_hi) ≤ f_k(U)`, and
`G_k(j) ≥ 2^-(n+1) > 0`.
*Proof.* `G/f_k(u_hi) = 2^-(x̂ − x(u_hi)) · E/(2^63·2^-r) ≥ 2^-(2^-48)(1 − 2^-57)
≥ 1 − 2^-48`, by L1 and L2. The upper bounds follow from `x̂ ≥ x(u_hi) ≥ x(U)`
and `E ≤ 2^63·2^-r`. Positivity follows from `E > 2^62`. So the law is
**support-preserving**: no acceptance probability is ever rounded to zero, at
any shell up to `K`. Because the integer part `n` is a pure power of two,
a tiny probability never has to be represented in fixed point.

**L4 (optional monotonicity cross-check).** `x̂` is non-decreasing in `J`, `E` is strictly
decreasing in `r`, and at a carry of `n` we have
`2^-n·E(r→1)/2^63 > 2^-(n+1) = 2^-(n+1)·E(0)/2^63`. So `G_k` is
non-increasing in `J`. This is used only by the second, independent table
certification and by the extreme-cell argument below. Correctness of the
resolver does not depend on it.

## 3. Accepted density

The accepted sub-density per proposal is
`q(k,u) = 2^-(k²+1) G_k(floor(2^60 u))`. Relative to the ideal
`p(k,u) = 2^-(k²+1) f_k(u)`, L1–L2 give

    exp(-L) <= q/p <= 1
    L = ln(2) ((2K+2) 2^-60 + 2^-48) - log(1 - 2^-57).

In particular `1 - exp(-L) <= 2^-38`. The normalized, signed, bounded
first-success law and its Rényi guarantee are derived in PRIVACY.md.

## 4. The table filter is an exact acceleration

For k<4, the top byte b of J selects a packed table row (A,R-1).
For each such row, the certificate must establish the following rational
inequalities for **every** J in that byte cell:

    A / 2^16 <= G_k(J) <= R / 2^16.

Write u_lo=b/256 and u_hi=(b+1)/256. From L3 and monotonicity of the
analytic f_k (not of the computed G),

    (1-2^-48) f_k(u_hi) <= G_k(J) <= f_k(u_lo).

It therefore suffices to certify

    A/2^16 <= (1-2^-45) f_k(u_hi),
    R/2^16 >= f_k(u_lo).

These are the primary table obligations. They do not require L4 or
enumeration of the 2^52 possible suffixes per cell.

The producer reveals the most significant byte v8 of the integer V
and, if unresolved, the next byte to obtain v16. The event V<E is
decided early when v16<A (accept) or v16>=R (reject), because the
conditional interval of V/2^(n+63) is
[v16/2^16,(v16+1)/2^16). The byte-level tests use exactly the same
interval inclusion. Unresolved prefixes continue the same V, never
redraw it. For k>=4 go directly to exact comparison.

Consequently early decisions agree with the eager finite decision
for every completion of J,V. Early acceptance fixes no constraint on
the unread J suffix. The native joint 16-bit draw gives the U and V
bytes from disjoint bit positions; the significance convention and
subsequent reads are part of native correspondence, not the law.

### Certificate obligations for Lean

Let S=2^200. Enclose 2^(-1/2^i) by dyadic integers l_i,h_i in units
of 1/S. Start l_0=h_0=S/2 and recursively take

    l_i = isqrt(S l_(i-1))
    h_i = ceil_sqrt(S h_(i-1)).

Prove the enclosure by the square-root inequalities
l_i^2 <= S l_(i-1) < (l_i+1)^2 and
(h_i-1)^2 < S h_(i-1) <= h_i^2.
Multiply enclosures with floor on lower endpoints and ceiling on
upper endpoints, using binary digits of an exponent; shift outward
by its integer part. This gives integer bounds (lo,hi) for
S 2^(-numerator/2^bits). The proof of enclosure soundness is generic;
it is independent of the table contents.

Check the fixed constants using only these natural-number comparisons:

- All 180 nonidentity factors c:
  c(S/2^64) <= lo and hi < (c+2)(S/2^64).
- All 1024 packed filter rows:
  A S^2 <= 2^16 lo_top (S-S/2^45) and
  R S >= 2^16 hi_bottom, with 0<=A<=R<=2^16.
- Sum the low accept thresholds for shells 0..2 and check the two
  rational success/failure inequalities in PRIVACY.md 5.4.

The arithmetic checks are finite and suitable for a proof-producing
decider. The real-valued enclosure lemma is required to lift them
to analytic bounds. The checked-in C++ constants must be the same
constants used by the formal checker; do not silently substitute
regenerated approximations. The Python checker in tests/test_k2_tables.py
executes these obligations today; it is not a Lean proof.
The independent extreme-cell check based on L4 and native tape
conformance remain regression evidence, not prerequisites for
the primary filter proof.

## 5. Termination and bounded state

The resolver reads at most 52 more bits of J and at most n+63 total bits of V
(n <= 2K+1). It reads `V` a byte at a time and stops at the first byte that
differs from the threshold's bits. The per-proposal state is
`(k, u8, v16, prefix60, n, r48, E)`. Each fractional decision terminates with acceptance or rejection. The
public resource certificate in PRIVACY.md ensures enough entropy for all
proposals and the finalizer.
