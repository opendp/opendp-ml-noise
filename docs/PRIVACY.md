# K2 privacy specification (normalized-lattice finalization, bounded proposals)

Specification and proof draft for the sole package mechanism. Neither
the proof nor the native implementation has been verified. Mathematical
claims concern the specified ideal-bit mechanism; implementation
correspondence and computational security are separate obligations.

All logarithms are natural unless a base is shown. `u = 2^-53`.

## 0. Proof boundaries

- **Information-theoretic.** The authoritative mechanism is the finite
  probability distribution in section 1, with independent randomness per
  coordinate. Its privacy theorem is section 2. Real-valued noise is an
  auxiliary coupling used only in the proof.
- **Implementation correspondence.** The CUDA sampler is a lazy evaluation
  of that finite distribution, using bounded uniform bit streams in the ideal
  model. Sections 5.3, 6 and 7 state its refinement obligations.
- **Computational.** Actual streams come from ChaCha20. Section 9 states
  the separate PRF assumption; no unconditional information-theoretic DP
  claim is made about the finite-key implementation.

Runtime, memory-access patterns, traces, intermediate centers and the producer's
internal transcripts are not released and are outside both statements.

## 1. The mechanism

### 1.1 Public parameters

| symbol | meaning | implementation |
| --- | --- | --- |
| `a` | positive normal binary32 physical multiplier, `a = m_a 2^e_a`, `2^23 <= m_a < 2^24` | `binary_multiplier_from_requested_scale` (rounds `sigma sqrt(2 ln 2)` up) |
| `sigma_eff` | `a / sqrt(2 ln 2) >= sigma` | |
| `q` | center-grid bits, `q = 42` | `NORMALIZED_GRID_BITS` |
| `p` | output precision, `1 <= p <= q - 1`; `t = q - p >= 1` | `precision` |
| `g`, `h` | center grid `g = a 2^-q`; output lattice `h = a 2^-p = 2^t g` | |
| `clip` | public binary64, `>= 0` | |
| `R` | `floor(clip / g)`, computed exactly; the clip radius is `R g <= clip` | `normalized_profile_new` |
| `K` | fixed shell bound, `K = 185362` | `NATIVE_SAMPLER_K_MAX` |
| `M` | fixed proposal limit, `M = 64` | `MAX_ATTEMPTS` |
| `r_hat` | `fl(2^q / a)`, one correctly rounded binary64 division | `inv_grid` |

**Eligibility** (decided from public parameters only, before any input is
read; `normalized_profile_new` rejects otherwise):

- E1 (support) `2R <= 2^q K`, i.e. `2 R g <= a K`. Hence `R < 2^61`.
- E2 (output range) for R > 0, the rounded physical values at indices 1
  and max(1, I_R) must be normal finite binary32, where
  `I_R = RN_even(R / 2^t)`. This is the implemented conservative check.
  R = 0 gives a constant zero and requires no output-range check.
- E3 (resources) the fixed stream capacity and trace width satisfy the
  compile-time inequalities in section 5.3. This is an implementation
  obligation, not a hypothesis needed to prove privacy of the finite law.

### 1.2 Center alignment (deterministic, per coordinate)

For input `mu_i` (finite binary64; non-finite inputs are outside the privacy domain and the package rejects the whole release):

    m_i  = min(max(mu_i, -clip), clip)               exact
    x_i  = fl(m_i * r_hat)                           one correctly rounded product
    C0_i = RN_even(x_i)                              to an integer
    C_i  = min(max(C0_i, -R), R)                     integer clamp

The aligned center is `c_i = C_i g`. If `R = 0` the release is the constant
`0.0f` and nothing is sampled.

### 1.3 Authoritative finite mechanism (per coordinate)

Work over integers and finite probability distributions. Define
`J in {0,...,2^60-1}`, and write `G_k(J)=E(k,J) / 2^(n(k,J)+63)`
for the exact rational threshold of [K2-LAW.md](K2-LAW.md).
The sole distribution for one complete proposal is

    Pr[accepted(k,J)] = 2^-(k^2+1) 2^-60 G_k(J),
      for 0 <= k <= K and 0 <= J < 2^60;
    s = sum_{k,J} Pr[accepted(k,J)];
    Pr[reject] = 1 - s.

Equivalently, draw a finite shell (with an extra reject outcome), a
uniform 60-bit J, and a uniform integer V in [0, 2^(n+63)).
Accept iff V < E. No enumeration of this exponentially large space
is needed to define or reason about its probability mass function.

Take the first accepted outcome of M independent complete proposals,
or FAIL if none accepts. This is equivalent to a single draw with masses

    Pr[FAIL] = (1-s)^M
    Pr[(k,J)] = Pr[accepted(k,J)] sum_{i=0}^{M-1} (1-s)^i.

Given success, choose an independent fair sign S in {+1,-1}. For the
integer aligned center C, define

    j = J div 2^(60-q)
    D = 2^q k + j
    N = C + D          if S = +1
        C - D - 1      if S = -1
    I = RN_even( clamp(2N+1, -2R, 2R) / 2^(t+1) ).

Here RN_even is exact integer rounding of a rational number, and
clamp is inclusive. The use of the midpoint 2N+1 distinguishes the
open unit interval on the negative side. Equivalently,

    I = I_R                        if N >= R
       -I_R                        if N+1 <= -R
       floor((N + 2^(t-1))/2^t)    otherwise.

Return `RN_f32(m_a I) 2^(e_a-p) = RN_f32(h I)`, with positive zero for
I = 0. R = 0 is the constant-zero mechanism; skip all draws in that case.

Vector release is the independent product over coordinates, mapped to
a single FAIL if any coordinate fails; otherwise return the whole
vector. No partial output or automatic retry.

### 1.4 Auxiliary continuous coupling (proof only)

Condition on success of one coordinate. Given (k,J), draw an independent
continuous uniform W on [0,1) and set U=(J+W) 2^-60, B=S(k+U).
The density of B on |b| < K+1 is

    f(b) = 2^(-b^2) w(b) / Z_K,
    w(b) = G_k(floor(2^60 u)) / f_k(u),
    k = floor|b|, u = frac|b|, f_k(u) = 2^-(2ku+u^2),

with normalizer Z_K. This follows directly from the accepted masses in
1.3: first-success conditioning multiplies every accepted mass by 1/s,
then the independent uniform suffix gives density 2^60 on each cell,
and the sign halves the density. Endpoints have zero mass.

The physical noise is aB. Lemma 6.1 shows that clipping and rounding the
continuous value Cg+aB gives exactly the finite output I and hence the
same binary32 release almost surely. W is not sampled by the package.

By K2-LAW.md L1-L3, for every k <= K,

    exp(-L) <= w <= 1,
    L = ln(2) ((2K+2) 2^-60 + 2^-48) - log(1-2^-57),
    eta = 1 - exp(-L) <= 2^-38.

## 2. Privacy of the finite aligned-center mechanism

Fix public a, R, p satisfying E1 and E2. Let C,C' be integer center
vectors in [-R,R]^d, with a public bound

    g ||C-C'||_2 <= D.

Define

    rho_core(D,d) = (1+eta) D^2 / (2 sigma_eff^2) + d L^2 / 2
    L_cap = -log(1 - 2^-(2K+1)/(1-eta))
    rho(D,d) = (sqrt(rho_core(D,d)) + sqrt(d/2) L_cap)^2.

**Theorem 2.1.** For every real alpha > 1, the finite vector mechanism
A of section 1.3 satisfies

    D_alpha(A(C) || A(C')) <= alpha rho(D,d)

in both orders. R = 0 has zero divergence. There is no exceptional delta:
the failure symbol is included exactly.

Proof: condition on success (5.4), couple with the continuous law (1.4,
6.1), apply the reweighted Gaussian theorem and tensorization (4), then
the support bridge and common-failure lemma (5). The finite rounding
and binary32 output are deterministic postprocessing. No floating-point
error bound, entropy buffer, device scheduler, cryptographic primitive
or subsampling theorem is a premise.

If there is a **public** upper bound d_active on the number of differing
aligned coordinates, d_active may replace d in the privacy bound, since
identical coordinates contribute zero divergence to the success law.
Use d in the common vector failure probability.

**Corollary 2.2 (package input).** For finite binary64 input vectors mu,mu'
with public L2 sensitivity Delta, put u=2^-53 and use the public bound

    D_public = Delta + sqrt(d) (g + 2 (2u+u^2) clip).

Then the mechanism applied to aligned centers from section 1.2 satisfies
Theorem 2.1 with D=D_public, by section 3. The two clamped input norms
may instead be bounded by a tighter public bound if the application has
one. The privacy guarantee must not be computed from private norms.

For scale accounting sigma_eff >= sigma; replacing sigma_eff by the
requested sigma in the denominator gives a conservative public bound.
For the fixed profile eta <= 2^-38 and L^2/2 <= 6.7e-24.

## 3. Alignment sensitivity

**Lemma 3.1 (per-coordinate error).** Let `psi(mu) = clamp_[-R,R](mu 2^q / a)`
(real-valued). Then `|C - psi(mu)| <= 1/2 + (2u + u^2) |m| 2^q / a`.

Proof. `R <= clip 2^q / a`, so `clamp_R(m 2^q/a) = clamp_R(mu 2^q/a) = psi`.
Both the integer clamp and `clamp_R` are 1-Lipschitz and agree on integers, so
`|C - psi| = |clamp_R(C0) - clamp_R(m 2^q/a)| <= |C0 - m 2^q/a|`.
`r_hat = (2^q/a)(1+d1)`, `x = m r_hat (1 + d2)`, `|d1|, |d2| <= u`, so
`|x - m 2^q/a| <= (2u + u^2)|m| 2^q/a` when no underflow occurs, and
`|C0 - x| <= 1/2`. If the product underflows, `|m 2^q/a| < 2^-1000`, and both
`x` and the exact value round to `C0 = 0`, so `|C0 - m 2^q/a| < 1/2`.
Overflow cannot occur: `|x| <= (1+u)^2 (R+1) < 2^62` by E1 and the definition of R. ∎

**Lemma 3.2 (public sensitivity).** For m,m' as in 1.2 and
||mu-mu'||_2 <= Delta,

    g ||C-C'||_2 <= Delta + g sqrt(d)
                         + (2u+u^2)(||m||_2 + ||m'||_2)
                  <= D_public.

Proof. psi is coordinatewise 1-Lipschitz after multiplication by g,
so ||psi(mu)-psi(mu')||_2 g <= Delta. Add the two error vectors from
Lemma 3.1, each of L2 norm at most (g/2)sqrt(d)+(2u+u^2)||m||_2.
Both clamped norms are at most clip sqrt(d). Thus the second bound
depends only on public parameters. The pair-specific first bound is
an intermediate inequality, not an accountant input. ∎

No exact rational division of private centers is needed. The implementation
performs exactly the operations in 1.2 (host: IEEE binary64 in the default
rounding mode; device: `__dmul_rn` semantics of `*` without fast-math, and
`__double2ll_rn`). The conformance suite must establish host/device agreement.

## 4. Gaussian core with multiplicative reweighting

Work in standard-normal coordinates `z = b sqrt(2 ln 2)`, so the noise is
`sigma_eff z` and a center shift `delta` is `h = delta / sigma_eff`.

**Theorem 4.1.** Let `w` be measurable with `1 - eta <= w <= 1`, `eta in
[0,1)`, `L = -log(1 - eta)`, `phi` the standard normal density, `c_w = E_phi
w`, `q(z) = phi(z) w(z) / c_w`. For every real `h` and `alpha > 1`,

    D_alpha(q(.) || q(. + h)) <= alpha ((1 + eta) h^2 + L^2) / 2.

Proof. Put `t = alpha - 1`, `H(v) = log E_phi[w(Z + v)]`.

1. *Curvature.* `F(v) = int phi(x - v) w(x) dx` is smooth (Gaussian
   convolution of a bounded measurable function; differentiate under the
   integral with Gaussian domination on compact `v`-sets). `F' = int (x - v)
   phi(x - v) w`, `F'' = int ((x - v)^2 - 1) phi(x - v) w`, so `H'' =
   Var_{q_v}(X) - 1` with `q_v` proportional to `phi(x - v) w(x)`. The density
   of `q_v` relative to `N(v, 1)` is `w / F(v) >= 1 - eta` (as `F <= 1`), and
   `Var_{q_v} X = inf_c E_{q_v}(X - c)^2 >= (1 - eta) inf_c E_{N(v,1)}(X -
   c)^2 = 1 - eta`. Hence `G(v) = H(v) + eta v^2 / 2` is convex.
2. *Tilting.* `phi(z)^alpha phi(z + h)^(-t) = phi(z - t h) exp(alpha t h^2 /
   2)`, so with `w_1 = w(Z + t h)`, `w_2 = w(Z + alpha h)`, `Z ~ phi`:

       exp(t D_alpha) = exp(alpha t h^2 / 2) E[w_1^alpha w_2^(-t)] / c_w.

3. *Cancellation.* Under `phi` reweighted by `w_1` let `B = log(w_1 / w_2)
   in [-L, L]` (width `2L`). Hoeffding's lemma at `t` and at `-1`:
   `log E e^(tB) <= t E B + t^2 L^2 / 2`, `log E e^(-B) <= -E B + L^2 / 2`.
   Adding `t` times the second cancels `E B`. Since `E e^(tB) = E[w_1^alpha
   w_2^(-t)] e^(-H(th))` and `E e^(-B) = e^(H(alpha h) - H(t h))`,

       log E[w_1^alpha w_2^(-t)] <= alpha H(t h) - t H(alpha h) + alpha t L^2 / 2.

4. *Convexity.* `t h = (t / alpha)(alpha h) + (1 / alpha) 0`, so `alpha G(t h)
   <= t G(alpha h) + G(0)`, i.e. `alpha H(t h) - t H(alpha h) - H(0) <= eta
   alpha t h^2 / 2`. With `H(0) = log c_w`, steps 2-4 give `t D_alpha <= alpha
   t ((1 + eta) h^2 + L^2) / 2`. ∎

**Corollary 4.2 (tensorization).** For independent coordinates with shifts
`h_i`, `sum_i h_i^2 <= D^2 / sigma_eff^2` gives `D_alpha <= alpha
rho_core(D,d)` (Renyi divergence of product measures adds). The `L^2` term is
quadratic in `eta`; no order inflation is used. This is an upper bound, not a
claim of optimality.

The full-support law used here is the K2 law with `w` extended by 1 for `|b|
>= K + 1`; section 5 restricts it.

## 5. Finite support, clipping, failure, resources

### 5.1 Support bridge

Let `P_c` be the law of `clip_[-Rg,Rg](c + a B)` with `B` from the full-support `q`
(in binary coordinates), and `P'_c` the law with `B` restricted to `|B| < K +
1` (renormalized). The removed mass `p_tail` is the same for every center.

**Lemma 5.1 (retention).** For `0 < R` and every `c in [-R g, R g]`, the
density of `P'_c (1 - p_tail)` relative to `P_c` is 1 on the open interior
and at least `r_* = 1 - 2^-(2K+1) / (1 - eta)` at each clip atom.

Proof. An interior output needs `|B| <= 2 R g / a <= K` (E1). At the upper
atom, with `x = (R g - c) / a in [0, K]`, the removed fraction is
`T(K + 1) / T_w(x)` where `T(y) = int_y^inf 2^-b^2 db` and `T_w` includes the
weight; `T_w >= (1 - eta) T`. Shifting the integral, `T(x + s) <= 2^-(2xs + s^2)
T(x)` for `x, s >= 0`; with `s = K + 1 - x`, `2xs + s^2 = (K + 1)^2 - x^2 >= 2K
+ 1`. The lower atom is symmetric. ∎

A deterministic output map (rounding to the lattice, binary32 conversion)
preserves the bound by conditional expectation. The width of the log
likelihood ratio between `P'_c` and `P_c` is at most `L_cap = -log r_*`
(normalization shifts it, not its width).

**Lemma 5.2 (bounded log-ratio).** If `log(dP/dQ)` takes values in an
interval of width `l`, then `D_alpha(P || Q), D_alpha(Q || P) <= alpha l^2 /
8`.

Proof. Under `P` let `X = log dP/dQ`; `E_P e^(-X) = 1`. Hoeffding at `-1`:
`0 <= -E_P X + l^2/8`. Hoeffding at `t = alpha - 1`: `log E_P e^(tX) <= t E_P X
+ t^2 l^2 / 8 <= t alpha l^2 / 8`, and `E_P e^(tX) = exp(t D_alpha(P||Q))`.
Swap `P, Q` for the other order. ∎

By tensorization the bridge between `P'_c` and `P_c` for the `d`-vector has
parameter `d L_cap^2 / 8` in both orders.

### 5.2 Composition (Holder chain)

**Lemma 5.3.** If `D_beta(P||Q) <= beta rho_1` and `D_beta(Q||R) <= beta
rho_2` for all `beta > 1`, then `D_alpha(P||R) <= alpha (sqrt(rho_1) +
sqrt(rho_2))^2`.

Proof. `E_R (dP/dR)^alpha = E_Q[(dP/dQ)^alpha (dQ/dR)^(alpha-1)]`; Holder with
conjugate `p, q`:

    D_alpha(P||R) <= (p alpha - 1)/(p (alpha - 1)) D_{p alpha}(P||Q)
                     + D_{1 + q (alpha - 1)}(Q||R)
                  <= alpha rho_1 + alpha^2 x rho_1/(alpha - 1) + alpha rho_2 + (alpha - 1) rho_2 / x

with `p = 1 + x`. The minimum over `x > 0` is at `x = ((alpha - 1)/alpha)
sqrt(rho_2 / rho_1)` and equals `alpha (sqrt(rho_1) + sqrt(rho_2))^2`. Zero
`rho`s by limits. ∎

Chain `P'_c -> P_c -> P_c' -> P'_c'`, apply 4.2 to the middle link (clipping
and rounding are postprocessing), and obtain `sqrt(rho(D,d)) = sqrt(rho_core(D,d)) + 2
sqrt(d L_cap^2 / 8)`, which is the theorem's `rho` before failure.

### 5.3 Bounded proposals, failure and resources

**Lemma 5.4 (exact conditional law).** The first-success finite masses
of 1.3 sum a geometric progression. Given success, (k,J) has mass
Pr[accepted(k,J)]/s. The failure probability is (1-s)^M, independent
of the aligned center. This follows by independence of the proposals;
there is no limiting argument.

For a simple rational lower bound on s, use only the certified table
accept cells for k=0,1,2. Let A_k be the sum of the 256 low 16-bit
accept thresholds for shell k. For each shell, the probability of
the conservative accept event given the shell is A_k/2^24. Hence

    s >= (16 A_0 + 8 A_1 + A_2)/2^29
      = 285096511/536870912 >= 531/1000.

The fixed sums A_0=13573449, A_1=7846954, A_2=5145695 are checked
by tests/test_k2_tables.py. The integer inequalities
1000*285096511 >= 531*536870912 and
10^21*(536870912-285096511)^64 <= 536870912^64 certify
Pr[FAIL per coordinate] <= 10^-21. No Gaussian integration,
numerical quadrature or approximate failure-rate estimate is needed.

**Lemma 5.5 (failure costs nothing).** Let `P = (1 - f) P_succ + f
delta_FAIL` and `Q = (1 - f) Q_succ + f delta_FAIL` with the same `f` and
`FAIL` outside the success support. Then `D_alpha(P||Q) <= D_alpha(P_succ ||
Q_succ)`.

Proof. The Renyi integral splits: `E_Q (dP/dQ)^alpha = (1 - f) E_{Q_succ}
(dP_succ/dQ_succ)^alpha + f`, a convex combination of a quantity `>= 1` and
1. ∎

For the vector, all-or-nothing failure with independent coordinates gives a
common `f = 1 - (1 - (1 - s_K)^M)^d`.

**Lemma 5.6 (no exhaustion; implementation obligation).** A complete proposal
reads at most `K^2 + 1` shell bits (the run is cut after `K^2 + 1` ones), at
most 60 bits of `U`, and at most `n + 63 <= 2K + 64` bits of `V` (`n =
floor(x_hat) <= 2k + 1`): at most `K^2 + 2K + 125` bits. The finalizer reads
one sign bit and refines `U` from the producer's depth (8 or 60) to depth 44 at
most: at most 37 bits. The stream supplies unit zero plus `4 (2^32 - 1)` continuation units,
each 128 bits. The 36-bit trace counter has greater capacity. Let
`N = 4 (2^32-1)+1`. The static certificate in
`native/detail/parameters.h` requires

    M (K^2+2K+125) < 128 (N-3).

The three reserved units cover producer rounding to a unit boundary,
discard of uncarried buffered bits, and finalization (at most 37 bits).
This sufficient bound prevents counter exhaustion and trace overflow on
every valid tape. The fixed inequality is checked at compile time by dividing the capacity
by the per-proposal bound, avoiding overflow. Hence the only
ideal-bit sampling failure is the event in Lemma 5.4.

Consequences:

- every rejected shell counts toward `M` (`sample_k_binary_counted`);
- conditional on success the noise has the declared K2 law (5.4);
- failure is independent of the private center (5.4), and costs no delta
  (5.5);
- finalization cannot fail by exhaustion, and its resource use, though it
  depends on the center (lazy resolution), is bounded by a reserve that is
  always present (5.6);
- every counter and trace field has the capacity it is asked to hold (E3, and
  `trace_pack` fails closed beyond it).

The fixed profile admits `R <= 2^41 K`. In physical units the maximum
grid-aligned clip radius is `92681 a`. A DP-SGD application must choose
public scale and clip within this constraint; the package does not switch
laws or reduce the proposal cap for inadmissible inputs.

## 6. Exact finite finalization (normalized lattice)

**Lemma 6.1 (open-interval index).** With `t >= 1`, `C` and `R` integers, and
`Y_g` in the open interval `(N, N + 1)` for an integer `N`, put
`clip_R(y)=clamp(y,-R,R)`. The index
`RN_even(clip_R(Y_g) / 2^t)` depends only on `N`.

Proof. Output midpoints `(i + 1/2) 2^t` and the clip points `+-R` are
integers. If `N >= R`, every value clips to `R`: index `RN_even(R / 2^t)`. If
`N + 1 <= -R`, index `-RN_even(R / 2^t)`. Otherwise `-R <= N < N + 1 <= R`, the
open interval contains no midpoint, rounding is constant on it, and equals
`floor((N + 2^(t-1)) / 2^t)`. Ties occur only at the attained clip point. ∎

`U` is continuous given acceptance (its density is piecewise constant on the
`2^-60` cells of `j`), so `Y_g` equals an endpoint with probability 0.

**Lemma 6.2 (lazy resolution).** At prefix depth `r <= q`, `Y_g` lies in an
open interval `(lo, hi)` of `2^(q-r)` units with integer endpoints. The index
of every completion lies between

    i_lo = -I_R if lo < -R;  I_R if lo >= R;  floor((lo + 2^(t-1)) / 2^t) otherwise
    i_hi =  I_R if hi > R;  -I_R if hi <= -R;  floor((hi + 2^(t-1) - 1) / 2^t) otherwise

(`I_R = RN_even(R / 2^t)`; the floors are the one-sided limits of rounding
from above at `lo` and from below at `hi`), and both bounds are attained by
completions. If `i_lo = i_hi` that is the index; refining further cannot change
it (nested intervals, monotone index). At depth `>= q` the interval is one
unit and `i_lo = i_hi` (Lemma 6.1). Prefixes deeper than `q` are truncated to
`q` bits. Therefore finalization always terminates with the exact index, and
draws at most 1 + 36 fresh bits. For R=0 the constant-zero shortcut
requires no bits.

**Lemma 6.3 (64-bit arithmetic).** `k <= K < 2^20` gives `2^q (k + 1) <=
2^62`; E1 gives `|C| <= R < 2^61`; so `|lo|, |hi| < 2^61 + 2^62`, and adding
`2^(t-1) <= 2^40` stays below `2^63`. Arithmetic right shift is floor
division. No 128-bit arithmetic is needed for any center or any `p <= 41`.

**Lemma 6.4 (binary32).** `|I| <= I_R < 2^60`, so `m_a |I| < 2^84`. The
implementation forms the exact product, keeps its top 64 bits with every
discarded bit OR-ed into bit 0 (binary32 rounds at bit 40 of that word, so the
sticky bit decides exactly), converts with round-to-nearest-even, and scales
by `2^(e_a - p + shift)`, exact by E2. `I = 0` releases `+0.0`; negative `I`
releases the negated value (rounding is odd-symmetric).

The finite finalizer depends on (C,S,k,J) alone. For U=(J+W)2^-60
as in 1.4, the floor of the noisy grid value is N from 1.3 almost surely.
Lemma 6.1 identifies its rounded index with the finite midpoint formula.
Thus the finite mechanism is the pushforward of the coupled continuous
law under clipping and rounding.

## 7. Refinement and formalization obligations

Prove the following layers independently. The finite law and its
privacy theorem do not import implementation or application proofs.

1. **Finite law and constants.** Natural/integer arithmetic and finite
   probability masses from K2-LAW.md and 1.3. Verify the table
   certificates and first-success formula, including the rational
   failure bound. No real-valued uniform or infinite stream is needed
   in this layer.
2. **Core privacy.** The continuous coupling, Gaussian reweighting,
   support bridge, tensorization, postprocessing and common-failure
   lemma establish Theorem 2.1. The floating-point alignment theorem
   is a separate corollary with a public sensitivity bound.
3. **Lazy refinement.** Model a finite uniform bit vector per sample,
   long enough for the certified worst-case resource use including
   discarded bits. An adaptive read of fresh distinct positions
   reveals independent uniform bits conditional on the previous
   transcript. The finite shell rule, table decisions, exact V-prefix
   comparison and sign/refinement operations therefore have the same
   distribution as eager draws in 1.3. In particular, early accept
   fixes no further constraint on J within its revealed cell; its
   unread bits remain uniform. On early reject the unread suffix is
   irrelevant. The finalizer needs only the top q bits of J, even if
   its nibble reads extend to depth 44. No completion need be
   materialized. Prove exact indices by Lemmas 6.1-6.2.
4. **Native correspondence.** Show fixed-width exponent/threshold
   arithmetic equals natural-number arithmetic, profile/alignment
   equals the specified IEEE operations, and the sticky-bit output
   conversion equals round-to-nearest-even. Establish trace field
   round trips, read/discard/resume nonreuse and capacity, then show
   scheduling and both pool fills preserve logical coordinate
   ownership and all-or-nothing release. Native test evidence is
   necessary but not a substitute for these proofs.
5. **Computational statement.** Section 9 is separate from the ideal
   finite distribution and assumes ChaCha20 security.

[SUBSAMPLING.md](SUBSAMPLING.md) is an optional application theorem
depending on the core privacy proof, not the converse. Implement the
formal development only against a validated frozen native revision;
do not introduce an unvalidated parallel production implementation.

## 8. What depends on what

| ingredient | used in | where checked |
| --- | --- | --- |
| K2 law, `eta`, `L` | 1.4, 4 | `K2-LAW.md`, `tests/test_k2_tables.py`, `host_k2_check` |
| E1 support | 3.1, 5.1, 6.3 | `normalized_profile_new` |
| E2 output range | 6.4 | `normalized_profile_new` |
| E3 resources | 5.6 | static assertions in `parameters.h` |
| alignment ops | 3 | `host_normalized_check` (exact-product reference, error bound) |
| finalizer exactness | 6 | `host_normalized_check` (eager reference, all depths), device verify |
| proposal counting | 5.4 | `host_normalized_check` (monotone cap, transcript identity) |

## 9. Computational statement (the implementation)

ChaCha20 is the only cryptographic primitive. PyTorch obtains a fresh
256-bit invocation key directly from the OS CSPRNG. JAX derives a secret
256-bit invocation key as specified below. There is no additional master
key, invocation counter or secondary key derivation in the sampler.

For a fixed invocation key, a group/sample identifier, address tag and
block counter map injectively into the 96-bit nonce and 32-bit counter.
Group block zero supplies disjoint 128-bit quarters to four coordinates;
continuation blocks belong exclusively to their logical coordinate.
The finalizer serves at most 64 retained unread bits, then resumes
at the first ungenerated unit. It never reuses a tape position. Continuation block recomputation may recover a different quarter of an already addressed block.

Under the multi-key ChaCha20 PRF assumption and secret independent OS
keys, replace the queried blocks by independent uniform blocks. The
injective addressing and disjoint quarters then give exactly the independent uniform finite bit vectors of section 7, apart from the usual computational
distinguishing advantage (including key collisions). This is a
simulation-based computational guarantee, not unconditional DP of a
finite-key stream. Keys and intermediate tapes are not released.

### JAX functional keys

A secret 256-bit OS root is generated outside JAX transformations.
The typed-key implementation uses the RFC 8439 block function with
nonce words (domain, 0, 0), counter i. Domains are split=1 (first eight
words, child index i), fold_in=2 (first eight words, uint32 data i),
random_bits=3 (full blocks), sampler=4 (counter zero, first eight words).
The Gaussian adapter consumes its input key via split(key, 1) and applies
domain 4 to the private child. The resulting 256-bit key is used directly
by the grouped stream. No truncation to 128 bits occurs.

Require secret roots, fresh derivation addresses per parent, unique draw
keys, and no key-dependent private branching outside the mechanism's
analysis. A hybrid replaces derived children and invocation keys by
independent uniform strings, then replaces sampler blocks by independent
uniform blocks. The advantage includes all PRF queries and possible key
collisions. This is under the same ChaCha20 assumption throughout.
Integer-seeded construction is rejected; raw wrapping is trusted and
deterministic test fixtures are not production keys. JAX split enables
opt-in key-reuse checks; vmap requires separate keys. Neither proves
provenance nor detects deliberate duplication. Keys must be passed
dynamically and remain secret. The adapter requires one visible local
CUDA device. Key handling and the computational reduction still require
independent review; the information-theoretic K2 theorem is unchanged.
