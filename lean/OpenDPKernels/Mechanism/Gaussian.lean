module

public import OpenDPKernels.Mechanism.Output

@[expose] public section

/-! The Gaussian measurement from the public request `(σ, clip, p)`.

The profile is derived as `normalized_profile_new` does:
`a = binary_multiplier_from_requested_scale(σ)` (the binary64 product
`σ · SQRT_2_LN2_UP`, one ulp up, rounded up to binary32), `r̂ = fl(2^42/a)`,
`R = ⌊clip 2^42/a⌋` exactly, `t = 42 - p`. The binary64/binary32 steps run on
Lean's native `Float`/`Float32`; no claim about their rounding is used. Instead
the constructor checks, exactly in rationals, the calibration `a ≥ σ c` with `c`
the value of `SQRT_2_LN2_UP_BITS` (true for the native derivation, whose every
rounding is upward), and `makeFloatIndices` checks `|r̂ - 2^42/a| ≤ u 2^42/a`.

`makeGaussian_public` restates the guarantee in terms of `σ`:
`ρ ≤ (1+2^-20)((1+2^-41)(1+2^-31) D²/(2σ²) + d/2^83) + (1+2^20) d/2^129`,
`D = Δ + ⌈√d⌉(a/2^42 + 2(2u+u²) clip)`, using `2·0.6931471808 ≤ (1+2^-31) c²`
(Mathlib's `log 2 < 0.6931471808` is already inside `ρ̂`). -/

namespace OpenDPKernels

open OpenDP

/-- `SQRT_2_LN2_UP_BITS`, as a binary64 and as its exact value. -/
def sqrt2ln2Up : Float := Float.ofBits 0x3FF2D6ABE44AFC44
def sqrt2ln2UpQ : ℚ := (2^52 + 0x2D6ABE44AFC44) / 2^52

/-- The largest finite binary32, as a binary64. -/
def float32MaxAsFloat : Float := Float.ofBits 0x47EFFFFFE0000000

/-- `binary_multiplier_from_requested_scale` for positive `σ`. -/
def deriveScale (sigma : Float) : Option Float32 :=
  let product := sigma * sqrt2ln2Up
  if !product.isFinite then none else
  let target := Float.ofBits (product.toBits + 1)   -- nextafter(product, +inf), product ≥ 0
  if target > float32MaxAsFloat then none else
  let snapped := target.toFloat32
  some (if snapped.toFloat < target then Float32.ofBits (snapped.toBits + 1) else snapped)

/-- `(m_a, e_a)` of a positive normal binary32, from its bits. -/
def scaleBits (bits : UInt32) : Option (Nat × Int) :=
  let e : Nat := (bits.toNat / 2^23) % 256
  if bits.toNat / 2^31 = 0 ∧ e ≠ 0 ∧ e ≠ 255 then
    some ((bits.toNat % 2^23 + 2^23 : Nat), ((e : Int) - 150))
  else none

/-- The public scale `a` derived from `σ` (0 if the derivation fails). -/
def publicScale (sigma : Float) : ℚ :=
  match deriveScale sigma with
  | some a32 => match scaleBits a32.toBits with
    | some (ma, ea) => scaleOf ma ea
    | none => 0
  | none => 0

/-- The Gaussian measurement for noise scale `σ`, clip and precision `p`
    (`1 ≤ p ≤ 41`), with binary32 output. -/
def makeGaussian (domain : VectorDomain (FloatDomain Float)) (dim : Nat) (sigma clip : Float)
    (p : Nat) : Option (VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat)
      (Option (List UInt32))) :=
  match decodeFloat sigma, decodeFloat clip, deriveScale sigma with
  | some sq, some cq, some a32 =>
    match scaleBits a32.toBits with
    | some (ma, ea) =>
      if 0 < sq ∧ 0 ≤ cq ∧ sq * sqrt2ln2UpQ ≤ scaleOf ma ea ∧ 1 ≤ p ∧ p < gridBits then
        makeF32 domain dim clip (4398046511104.0 / a32.toFloat) ma ea  -- r̂ = 2^42 / a
          ⌊cq * 2^gridBits / scaleOf ma ea⌋.toNat (gridBits - p)
      else none
    | none => none
  | _, _, _ => none

/-- `ρ` in terms of `σ` and the public distance `D`. -/
def rhoSigma (d : Nat) (sigma D : ℚ) : ℚ :=
  (1 + 1/2^20) * ((1 + 1/2^41) * (1 + 1/2^31) * D^2 / (2 * sigma^2) + d / 2^83) +
    (1 + 2^20) * d / 2^129

theorem sqrt2ln2Up_bound : (2 * 0.6931471808 : ℚ) ≤ (1 + 1/2^31) * sqrt2ln2UpQ^2 := by
  unfold sqrt2ln2UpQ; norm_num

theorem rhoHat_le_rhoSigma (d : Nat) (D sigma a : ℚ) (hs : 0 < sigma)
    (ha : sigma * sqrt2ln2UpQ ≤ a) :
    rhoHat d (D * (2^gridBits / a)) ≤ rhoSigma d sigma D := by
  have hc : (0 : ℚ) < sqrt2ln2UpQ := by norm_num [sqrt2ln2UpQ]
  have ha0 : 0 < a := lt_of_lt_of_le (mul_pos hs hc) ha
  have hsq : sigma^2 * sqrt2ln2UpQ^2 ≤ a^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) ha 2
  have key : (2 * 0.6931471808) * (D * (2^gridBits / a))^2 / 2^85 ≤
      (1 + 1/2^31) * D^2 / (2 * sigma^2) := by
    have he : (2 * 0.6931471808) * (D * (2^gridBits / a))^2 / 2^85 =
        0.6931471808 * D^2 / a^2 := by
      unfold gridBits; field_simp
    rw [he, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 := sqrt2ln2Up_bound
    have hD : 0 ≤ D^2 := sq_nonneg D
    have h2 : 2 * 0.6931471808 * sigma^2 ≤ (1 + 1/2^31) * a^2 :=
      calc 2 * 0.6931471808 * sigma^2 ≤ (1 + 1/2^31) * sqrt2ln2UpQ^2 * sigma^2 := by gcongr
        _ = (1 + 1/2^31) * (sigma^2 * sqrt2ln2UpQ^2) := by ring
        _ ≤ (1 + 1/2^31) * a^2 := by gcongr
    nlinarith
  unfold rhoHat rhoSigma
  have hr : (1 + 1/2^41 : ℚ) * (2 * 0.6931471808) * (D * (2^gridBits / a))^2 / 2^85 =
      (1 + 1/2^41) * ((2 * 0.6931471808) * (D * (2^gridBits / a))^2 / 2^85) := by ring
  have hr' : (1 + 1/2^41 : ℚ) * (1 + 1/2^31) * D^2 / (2 * sigma^2) =
      (1 + 1/2^41) * ((1 + 1/2^31) * D^2 / (2 * sigma^2)) := by ring
  rw [hr, hr']
  gcongr

/-- **The guarantee in terms of `σ`.** For inputs in the domain at
    L2 distance `Δ`, the binary32 releases satisfy zCDP at
    `rhoSigma dim σ D` in both orders, `D = Δ + ⌈√dim⌉(a/2^42 + 2(2u+u²)clip)`
    with the public scale `a = publicScale σ`. -/
theorem makeGaussian_public (domain : VectorDomain (FloatDomain Float)) (dim : Nat)
    (sigma clip : Float) (p : Nat)
    (m : VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat)
      (Option (List UInt32)))
    (h : makeGaussian domain dim sigma clip p = some m) (sq c : ℚ)
    (hs : decodeFloat sigma = some sq) (hc : decodeFloat clip = some c)
    (x y : List Float) (hx : Domain.member m.inputDomain x) (hy : Domain.member m.inputDomain y)
    (Δ : ℚ) (hxy : MetricSpace.close m.inputDomain m.inputMetric x y Δ) :
    let D := Δ + (ceilSqrt dim : ℚ) * (publicScale sigma / 2^gridBits +
        2 * (2 * unitRoundoff + unitRoundoff^2) * c)
    ZCDP.Holds (rhoSigma dim sq D) (m.eval x).law (m.eval y).law ∧
      ZCDP.Holds (rhoSigma dim sq D) (m.eval y).law (m.eval x).law := by
  intro D
  unfold makeGaussian at h
  rw [hs, hc] at h
  cases hd : deriveScale sigma with
  | none => simp [hd] at h
  | some a32 =>
    cases hb : scaleBits a32.toBits with
    | none => simp [hd, hb] at h
    | some me =>
      obtain ⟨ma, ea⟩ := me
      simp only [hd, hb] at h
      split_ifs at h with hv
      have hpub : publicScale sigma = scaleOf ma ea := by
        unfold publicScale; rw [hd]; simp only; rw [hb]
      have hp := makeF32_public _ _ _ _ _ _ _ _ m h c hc x y hx hy Δ hxy
      simp only at hp
      rw [← hpub] at hp
      have hle := rhoHat_le_rhoSigma dim D sq (publicScale sigma) hv.1 (hpub ▸ hv.2.2.1)
      exact ⟨ZCDP.weaken _ _ _ _ hp.1 hle, ZCDP.weaken _ _ _ _ hp.2 hle⟩

end OpenDPKernels
