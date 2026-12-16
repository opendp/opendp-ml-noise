# Poisson subsampling (integer orders, add/remove)

Optional application-level theorem, not part of the sampler or the core
formalization dependency graph. The package does not implement subsampling
or a privacy accountant. This proof is a draft. All hypotheses and
quantities are from [PRIVACY.md](PRIVACY.md), especially Theorem 2.1 and
sections 4 and 5. Use a uniform public aligned sensitivity D for every
conditioned pair of centers.

For the symmetric full-support law of section 4 and translations `Q`, `P_1`
whose aligned centers differ by at most `D`, Poisson sampling at rate
`r` gives `P = (1 - r) Q + r P_1`. Let `A = dP_1/dQ`. For integer `alpha >=
2`,

    D_alpha(P || Q) <= (1/(alpha - 1)) log sum_{j=0}^{alpha} binom(alpha, j)
                          (1 - r)^(alpha - j) r^j exp(j (j - 1) rho_core(D,d)),

since `E_Q A^j = exp((j - 1) D_j(P_1||Q)) <= exp(j (j - 1) rho_core(D,d))` and the
`j = 0, 1` moments are 1.

**Reverse order.** Reflection about the midpoint of the two centers maps `Q`
to `P_1` (the law is symmetric), so `E_Q f(A) = E_Q[A f(1/A)]`. Let `F(x) =
x^alpha - x^(1 - alpha)`. We need `E_Q F(1 - r + r A) >= 0`, which gives
`D_alpha(Q || P) <= D_alpha(P || Q)`. By the reflection identity,
`2 E_Q F(X(A)) = E_Q g(A)` with `X(t) = 1 - r + r t` and `g(t) = F(X(t)) + t
F(X(1/t))`. Since `g(1/t) = g(t) / t`, it suffices that `g(t) >= 0` for `t >=
1`. There, with `x = X(t)`, `y = X(1/t)`: `F(1/s) = -F(s)/s`, `F` is convex on
`[1, inf)` for `alpha > 1` with `F(1) = 0`, `xy >= 1`, and `x - 1 = t(1 -
y)`. The cases `r=0` or `t=1` give `g(t)=0` directly; otherwise convexity gives `F(x)/(x - 1) >= F(1/y)/(1/y - 1)`, i.e. `F(x) >= t y
F(1/y) = -t F(y)`. ∎

The common random subsample is removed by conditioning on it and joint
convexity of the Renyi power integral; this needs a uniform aligned
sensitivity and a public normalization (a data-dependent batch denominator is
not covered). Clipping, rounding and the binary32 map are postprocessing. The
support restriction applies to both mixtures with the same removed mass and
retention `>= r_*`, which at a fixed order raises the bound by at most
`-log(1 - p_tail)/(alpha - 1) - log r_*`, `p_tail <= 2 Phibar(sqrt(2 ln 2)(K
+ 1)) / (1 - eta)`. Failure is handled by Lemma 5.5. Not covered:
fractional-order sampled-Gaussian formulas, sampling without replacement,
replace-one adjacency, other amplification schemes.
