module

public import OpenDPKernels.Privacy.Coupling
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Positivity
public meta import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! The full-support density in standard-normal coordinates and its output laws
(PRIVACY.md 4, 4.1, 5.1): `dens` is the reweighted Gaussian of Theorem 4.1 at
scale `κ`, and `fullLaw_moment` bounds the Rényi moments of its grid outputs. -/

open Real ProbabilityTheory MeasureTheory
open scoped ENNReal

namespace OpenDPKernels

open OpenDP

/-! ### Standard-normal coordinates `z = κ b` (PRIVACY.md 4) -/

/-- `κ = √(2 ln 2)`, so that `2^-b² = exp(-(κ b)²/2)`. -/
noncomputable def kappa : ℝ := √(2 * log 2)

theorem log_two_pos : 0 < log 2 := log_pos (by norm_num)

theorem kappa_pos : 0 < kappa := Real.sqrt_pos.mpr (by linarith [log_two_pos])

theorem kappa_sq : kappa ^ 2 = 2 * log 2 := Real.sq_sqrt (by linarith [log_two_pos])

/-- The weight in standard-normal coordinates. -/
noncomputable def wz (z : ℝ) : ℝ := weight (z / kappa)

/-- `η = 1 - e^-L`. -/
noncomputable def etaK : ℝ := 1 - exp (-Lw)

theorem Lw_pos : 0 < Lw := by
  rw [Lw]
  have h1 : log (1 - 1/2^57) < 0 := log_neg (by norm_num) (by norm_num)
  have : (0:ℝ) < (2*K+2)/2^60 + 1/2^48 := by positivity
  nlinarith [log_two_pos]

theorem measurable_weight : Measurable weight := measurable_base.div measurable_exp2Neg_sq

theorem wz_weight : ReweightedGaussian.Weight wz etaK where
  measurable := measurable_weight.comp (measurable_id.div_const _)
  eta_nonneg := by
    have : exp (-Lw) ≤ 1 := exp_le_one_iff.mpr (by linarith [Lw_pos])
    simp only [etaK]; linarith
  eta_lt_one := by simp only [etaK]; linarith [exp_pos (-Lw)]
  lower z := by simp only [etaK,sub_sub_cancel]; exact (weight_bounds _).1
  upper z := (weight_bounds _).2

theorem L_etaK : ReweightedGaussian.L etaK = Lw := by
  simp [ReweightedGaussian.L,etaK]

/-- The normalized K2 density in binary coordinates, `κ q(κ b)`. -/
noncomputable def dens (b : ℝ) : ℝ := kappa * ReweightedGaussian.density wz (kappa * b)

/-- Proportionality constant between `base` and `dens`. -/
noncomputable def lam : ℝ := ReweightedGaussian.conv wz 0 * √(2 * π) / kappa

theorem lam_pos : 0 < lam :=
  div_pos (mul_pos (ReweightedGaussian.conv_pos wz_weight 0) (by positivity)) kappa_pos

theorem dens_pos (b : ℝ) : 0 < dens b :=
  mul_pos kappa_pos (div_pos (mul_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero) (wz_weight.pos _))
    (ReweightedGaussian.conv_pos wz_weight 0))

theorem base_eq (b : ℝ) : base b = lam * dens b := by
  have hc := ReweightedGaussian.conv_pos wz_weight 0
  have hk := kappa_pos
  have ht := exp2Neg_pos (b^2)
  have hw : wz (kappa * b) = base b / exp2Neg (b^2) := by
    simp only [wz,weight]
    rw [mul_div_cancel_left₀ _ hk.ne']
  have he : exp (-(kappa * b)^2/2) = exp2Neg (b^2) := by
    rw [exp2Neg_eq_exp,mul_pow,kappa_sq]
    congr 1
    ring
  simp only [lam,dens,ReweightedGaussian.density,gaussianPDFReal_def,hw]
  simp only [NNReal.coe_one,sub_zero,mul_one,he]
  field_simp

theorem dens_eq (b : ℝ) : dens b = lam⁻¹ * base b := by
  rw [base_eq,← mul_assoc,inv_mul_cancel₀ lam_pos.ne',one_mul]

theorem measurable_dens : Measurable dens := by
  rw [funext dens_eq]
  exact measurable_base.const_mul _

theorem lintegral_scale (F : ℝ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ b, F (kappa * b) = ENNReal.ofReal kappa⁻¹ * ∫⁻ z, F z := by
  rw [← lintegral_map hF (measurable_const_mul kappa),Real.map_volume_mul_left kappa_pos.ne',
    lintegral_smul_measure,abs_of_pos (inv_pos.mpr kappa_pos)]
  rfl

theorem measurable_density : Measurable (ReweightedGaussian.density wz) :=
  ((measurable_gaussianPDFReal 0 1).mul wz_weight.measurable).div_const _

theorem lintegral_dens : ∫⁻ b, ENNReal.ofReal (dens b) = 1 := by
  have hm : Measurable fun z => ENNReal.ofReal (kappa * ReweightedGaussian.density wz z) :=
    (measurable_density.const_mul kappa).ennreal_ofReal
  have hd : Measurable fun z => ENNReal.ofReal (ReweightedGaussian.density wz z) :=
    measurable_density.ennreal_ofReal
  change ∫⁻ b, (fun z => ENNReal.ofReal (kappa * ReweightedGaussian.density wz z)) (kappa * b) = 1
  rw [lintegral_scale _ hm]
  simp only [ENNReal.ofReal_mul kappa_pos.le]
  rw [lintegral_const_mul _ hd,ReweightedGaussian.lintegral_density wz_weight,mul_one,
    ← ENNReal.ofReal_mul (inv_pos.mpr kappa_pos).le,inv_mul_cancel₀ kappa_pos.ne',ENNReal.ofReal_one]

/-! ### Middle link: full-support output laws (PRIVACY.md 4.1, 5.1) -/

/-- Inputs `b` whose grid position at center `C` releases `o`. -/
def outSet (ψ : ℤ → Fin n) (C : ℤ) (o : Fin n) : Set ℝ := {b | ψ (gridFloor C b) = o}

theorem measurable_gridFloor (C : ℤ) : Measurable (gridFloor C) :=
  Int.measurable_floor.comp (measurable_const.add (measurable_const.mul measurable_id))

theorem measurableSet_outSet (ψ : ℤ → Fin n) (C : ℤ) (o : Fin n) : MeasurableSet (outSet ψ C o) :=
  ((measurable_of_countable ψ).comp (measurable_gridFloor C)) (measurableSet_singleton o)

theorem iUnion_outSet (ψ : ℤ → Fin n) (C : ℤ) : ⋃ o, outSet ψ C o = Set.univ := by
  ext b
  simp only [Set.mem_iUnion,Set.mem_univ,iff_true]
  exact ⟨_,rfl⟩

theorem disjoint_outSet (ψ : ℤ → Fin n) (C : ℤ) : Pairwise (Function.onFun Disjoint (outSet ψ C)) := by
  intro o o' ho
  exact Set.disjoint_left.mpr fun b h1 h2 => ho (h1.symm.trans h2)

/-- The output law `P_C` of the full-support density (proof only). -/
noncomputable def fullLaw (ψ : ℤ → Fin n) (C : ℤ) : Law (Fin n) :=
  fun o => ∫⁻ b in outSet ψ C o, ENNReal.ofReal (dens b)

/-- Grid shift between two centers. -/
noncomputable def gridShift (C C' : ℤ) : ℝ := ((C' - C : ℤ) : ℝ) / 2^gridBits

theorem fullLaw_shift (ψ : ℤ → Fin n) (C C' : ℤ) (o : Fin n) :
    fullLaw ψ C' o = ∫⁻ b in outSet ψ C o, ENNReal.ofReal (dens (b - gridShift C C')) := by
  set δ := gridShift C C'
  have hset : outSet ψ C' o = (fun b => b + δ) ⁻¹' outSet ψ C o := by
    ext b
    simp only [outSet,gridFloor,Set.mem_preimage,Set.mem_ofPred_eq,δ,gridShift]
    rw [show (C : ℝ) + 2^gridBits * (b + ((C' - C : ℤ) : ℝ) / 2^gridBits) = C' + 2^gridBits * b by
      push_cast; field_simp; ring]
  let G := (outSet ψ C o).indicator fun y => ENNReal.ofReal (dens (y - δ))
  have hpt (b : ℝ) : (outSet ψ C' o).indicator (fun y => ENNReal.ofReal (dens y)) b = G (b + δ) := by
    rw [hset]
    by_cases hb : b + δ ∈ outSet ψ C o <;> simp [G,Set.indicator,hb]
  unfold fullLaw
  rw [← lintegral_indicator (measurableSet_outSet ψ C' o),← lintegral_indicator (measurableSet_outSet ψ C o)]
  simp only [hpt]
  exact lintegral_add_right_eq_self G δ

theorem fullLaw_le_one (ψ : ℤ → Fin n) (C : ℤ) (o : Fin n) : fullLaw ψ C o ≤ 1 :=
  (setLIntegral_le_lintegral _ _).trans lintegral_dens.le

theorem fullLaw_ne_top (ψ : ℤ → Fin n) (C : ℤ) (o : Fin n) : fullLaw ψ C o ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (fullLaw_le_one ψ C o)

/-- Theorem 4.1 for the full-support output laws at centers `C` and `C'`. -/
theorem fullLaw_moment (ψ : ℤ → Fin n) (C C' : ℤ) (α : ℝ) (hα : 1 < α) :
    (∑' o, fullLaw ψ C o ^ α * fullLaw ψ C' o ^ (1-α)) ≤
      ENNReal.ofReal (exp (((1 + etaK) * (kappa * ((C - C' : ℤ) : ℝ) / 2^gridBits)^2 + Lw^2) / 2 *
        α * (α - 1))) := by
  set δ := gridShift C C'
  set h := kappa * ((C - C' : ℤ) : ℝ) / 2^gridBits
  let f := fun b => ENNReal.ofReal (dens b)
  let g := fun b => ENNReal.ofReal (dens (b - δ))
  let m := fun b => f b ^ α * g b ^ (1-α)
  have hf : Measurable f := measurable_dens.ennreal_ofReal
  have hg : Measurable g := (measurable_dens.comp (measurable_sub_const δ)).ennreal_ofReal
  have hm : Measurable m := (hf.pow_const _).mul (hg.pow_const _)
  have hcell (o : Fin n) : fullLaw ψ C o ^ α * fullLaw ψ C' o ^ (1-α) ≤ ∫⁻ b in outSet ψ C o, m b := by
    rw [fullLaw_shift ψ C C' o]
    refine cellMoment _ f g hf hg (fun b => ?_) (fun b => ENNReal.ofReal_ne_top) α hα ?_
    · exact (ENNReal.ofReal_pos.mpr (dens_pos _)).ne'
    · rw [← fullLaw_shift ψ C C' o]
      exact fullLaw_ne_top ψ C' o
  have hdis := disjoint_outSet ψ C
  -- Gaussian coordinates.
  have hκ := kappa_pos
  let G := fun z => ENNReal.ofReal (ReweightedGaussian.density wz z) ^ α *
    ENNReal.ofReal (ReweightedGaussian.density wz (z + h)) ^ (1-α)
  have hG : Measurable G :=
    (measurable_density.ennreal_ofReal.pow_const _).mul
      ((measurable_density.comp (measurable_add_const h)).ennreal_ofReal.pow_const _)
  have hmG (b : ℝ) : m b = ENNReal.ofReal kappa * G (kappa * b) := by
    have hz : kappa * (b - δ) = kappa * b + h := by
      simp only [δ,h,gridShift]
      push_cast
      ring
    simp only [m,f,g,G,dens,hz]
    rw [ENNReal.ofReal_mul hκ.le,ENNReal.ofReal_mul hκ.le,
      ENNReal.mul_rpow_of_nonneg _ _ (by linarith),
      ENNReal.mul_rpow_of_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top]
    have hk0 : ENNReal.ofReal kappa ≠ 0 := (ENNReal.ofReal_pos.mpr hκ).ne'
    calc _ = (ENNReal.ofReal kappa ^ α * ENNReal.ofReal kappa ^ (1-α)) *
          (ENNReal.ofReal (ReweightedGaussian.density wz (kappa * b)) ^ α *
            ENNReal.ofReal (ReweightedGaussian.density wz (kappa * b + h)) ^ (1-α)) := by ring
      _ = _ := by
        rw [← ENNReal.rpow_add _ _ hk0 ENNReal.ofReal_ne_top,add_sub_cancel,ENNReal.rpow_one]
  have hscale : ∫⁻ b, m b = ∫⁻ z, G z := by
    simp only [hmG]
    rw [lintegral_const_mul (f := fun b => G (kappa * b)) _ (hG.comp (measurable_const_mul kappa)),
      lintegral_scale G hG,
      ← mul_assoc,← ENNReal.ofReal_mul hκ.le,mul_inv_cancel₀ hκ.ne',ENNReal.ofReal_one,one_mul]
  have hmom := ReweightedGaussian.renyi_moment wz_weight h α hα
  rw [L_etaK] at hmom
  calc _ ≤ ∑' o, ∫⁻ b in outSet ψ C o, m b := tsum_le_tsum hcell
    _ = ∫⁻ b in ⋃ o, outSet ψ C o, m b := (lintegral_iUnion (measurableSet_outSet ψ C) hdis m).symm
    _ ≤ ∫⁻ b, m b := setLIntegral_le_lintegral _ _
    _ = ∫⁻ z, G z := hscale
    _ ≤ _ := hmom

end OpenDPKernels
