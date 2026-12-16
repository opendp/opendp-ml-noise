module

public import Mathlib.Probability.Distributions.Gaussian.Real
public meta import Mathlib.Probability.Moments.MGFAnalytic
public meta import Mathlib.Probability.Moments.Tilted
public meta import Mathlib.Probability.Moments.SubGaussian
public meta import Mathlib.Analysis.Convex.Deriv

@[expose] public section

/-! Rényi divergence of a reweighted Gaussian (PRIVACY.md Theorem 4.1).

For a measurable weight `1 - η ≤ w ≤ 1`, the normalized density
`q = φ w / E_φ w` satisfies, for every shift `h` and order `α > 1`,
`D_α(q ‖ q(· + h)) ≤ α ((1+η) h² + L²) / 2` with `L = -log (1 - η)`.

The curvature step writes `log E_φ w(Z + v) = Λ(v) - v²/2`, where `Λ` is the
cumulant-generating function of the measure `φ w dx`; Mathlib identifies
`Λ''` with a tilted variance. -/

open MeasureTheory ProbabilityTheory Real
open scoped ContDiff

namespace OpenDPKernels.ReweightedGaussian

/-- A weight bounded in `[1 - η, 1]`. -/
structure Weight (w : ℝ → ℝ) (η : ℝ) : Prop where
  measurable : Measurable w
  eta_nonneg : 0 ≤ η
  eta_lt_one : η < 1
  lower : ∀ x, 1 - η ≤ w x
  upper : ∀ x, w x ≤ 1

/-- The standard Gaussian law. -/
noncomputable abbrev γ : Measure ℝ := gaussianReal 0 1

/-- The finite measure `w dγ`. -/
noncomputable def nu (w : ℝ → ℝ) : Measure ℝ := γ.withDensity (fun x => ENNReal.ofReal (w x))

/-- `F(v) = E_φ w(Z + v)`. -/
noncomputable def conv (w : ℝ → ℝ) (v : ℝ) : ℝ := ∫ x, w (x + v) ∂γ

variable {w : ℝ → ℝ} {η : ℝ}

theorem Weight.pos (hw : Weight w η) (x : ℝ) : 0 < w x := by
  have := hw.lower x; have := hw.eta_lt_one; linarith

theorem integral_nu (hw : Weight w η) (g : ℝ → ℝ) :
    ∫ x, g x ∂nu w = ∫ x, w x * g x ∂γ := by
  have hm : Measurable (fun x => Real.toNNReal (w x)) := hw.measurable.real_toNNReal
  rw [nu,show (fun x => ENNReal.ofReal (w x)) = fun x => ((Real.toNNReal (w x) : NNReal) : ENNReal)
    from rfl,integral_withDensity_eq_integral_smul hm]
  congr 1
  funext x
  rw [NNReal.smul_def,Real.coe_toNNReal _ (hw.pos x).le,smul_eq_mul]

theorem integrable_nu (hw : Weight w η) {g : ℝ → ℝ} (hg : Integrable g γ) :
    Integrable g (nu w) := by
  have hm : Measurable (fun x => Real.toNNReal (w x)) := hw.measurable.real_toNNReal
  rw [nu,show (fun x => ENNReal.ofReal (w x)) = fun x => ((Real.toNNReal (w x) : NNReal) : ENNReal)
    from rfl,integrable_withDensity_iff_integrable_smul hm]
  refine hg.bdd_mul (c := 1) hm.coe_nnreal_real.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs,Real.coe_toNNReal _ (hw.pos x).le,abs_of_pos (hw.pos x)]
  exact hw.upper x

theorem nu_ne_zero (hw : Weight w η) : nu w ≠ 0 := by
  intro h
  have h1 : ∫ x, (1 : ℝ) ∂nu w = 0 := by rw [h]; simp
  rw [integral_nu hw] at h1
  have h2 : 0 < ∫ x, w x * 1 ∂γ := by
    have : (1 - η) ≤ ∫ x, w x * 1 ∂γ := by
      calc (1 - η) = ∫ x, (1 - η) ∂γ := by simp
        _ ≤ _ := integral_mono (by simp) ((integrable_const 1).bdd_mul (c := 1)
            hw.measurable.aestronglyMeasurable (ae_of_all _ fun x => by
              rw [Real.norm_eq_abs,abs_of_pos (hw.pos x)]; exact hw.upper x) |>.congr
              (ae_of_all _ fun x => by simp)) (fun x => by simpa using hw.lower x)
    have := hw.eta_lt_one
    linarith
  linarith

theorem integrable_exp_nu (hw : Weight w η) (v : ℝ) :
    Integrable (fun x => exp (v * x)) (nu w) :=
  integrable_nu hw (integrable_exp_mul_gaussianReal v)

theorem integrableExpSet_nu (hw : Weight w η) : integrableExpSet id (nu w) = Set.univ := by
  ext v
  simpa [integrableExpSet] using integrable_exp_nu hw v

theorem mem_interior_nu (hw : Weight w η) (v : ℝ) : v ∈ interior (integrableExpSet id (nu w)) := by
  rw [integrableExpSet_nu hw,interior_univ]
  trivial

theorem mgf_nu (hw : Weight w η) (v : ℝ) : mgf id (nu w) v = ∫ x, w x * exp (v * x) ∂γ := by
  rw [mgf,integral_nu hw]
  rfl

theorem mgf_nu_pos (hw : Weight w η) (v : ℝ) : 0 < mgf id (nu w) v :=
  mgf_pos' (nu_ne_zero hw) (integrable_exp_nu hw v)

theorem mgf_nu_le (hw : Weight w η) (v : ℝ) : mgf id (nu w) v ≤ mgf id γ v := by
  rw [mgf_nu hw,mgf]
  apply integral_mono_of_nonneg (ae_of_all _ fun x => by
    have := hw.pos x; positivity) (integrable_exp_mul_gaussianReal v)
  exact ae_of_all _ fun x => by
    have := hw.upper x
    have := exp_pos (v * x)
    nlinarith

theorem pdf_shift (y v : ℝ) :
    gaussianPDFReal 0 1 (y - v) = gaussianPDFReal 0 1 y * exp (v * y - v^2/2) := by
  simp only [gaussianPDFReal_def,NNReal.coe_one,sub_zero,mul_one]
  rw [mul_assoc,← exp_add]
  congr 2
  ring

/-- Gaussian tilting: `E_φ w(Z+v) = exp(-v²/2) E_φ[w(Z) e^{vZ}]`. -/
theorem conv_eq (hw : Weight w η) (v : ℝ) :
    conv w v = exp (-v^2/2) * mgf id (nu w) v := by
  have h1 : (1 : NNReal) ≠ 0 := one_ne_zero
  rw [conv,integral_gaussianReal_eq_integral_smul h1,mgf_nu hw,
    integral_gaussianReal_eq_integral_smul h1,← integral_const_mul]
  have he := integral_add_right_eq_self
    (fun y => gaussianPDFReal 0 1 (y - v) * w y) (μ := volume) v
  simp only [add_sub_cancel_right] at he
  simp only [smul_eq_mul]
  rw [he]
  congr 1
  funext y
  rw [pdf_shift]
  rw [show v * y - v^2/2 = -v^2/2 + v * y by ring,exp_add]
  ring

theorem conv_pos (hw : Weight w η) (v : ℝ) : 0 < conv w v := by
  rw [conv_eq hw]
  exact mul_pos (exp_pos _) (mgf_nu_pos hw v)

theorem log_conv (hw : Weight w η) (v : ℝ) :
    log (conv w v) = cgf id (nu w) v - v^2/2 := by
  rw [conv_eq hw,log_mul (exp_pos _).ne' (mgf_nu_pos hw v).ne',log_exp,cgf]
  ring

theorem cgf_gaussian : cgf id γ = fun t => t^2/2 := by
  funext t
  rw [cgf,mgf_id_gaussianReal]
  simp

theorem cgf_gaussian_two (v : ℝ) : iteratedDeriv 2 (cgf id γ) v = 1 := by
  rw [cgf_gaussian,iteratedDeriv_succ,iteratedDeriv_one]
  have hd : deriv (fun t : ℝ => t^2/2) = fun t => t := by
    funext t
    simp
  rw [hd]
  simp

/-- Lower curvature: `Λ''(v) ≥ 1 - η`. -/
theorem cgf_two_ge (hw : Weight w η) (v : ℝ) :
    1 - η ≤ iteratedDeriv 2 (cgf id (nu w)) v := by
  have hv := mem_interior_nu hw v
  rw [iteratedDeriv_two_cgf_eq_integral hv]
  set m := deriv (cgf id (nu w)) v
  have hvγ : v ∈ interior (integrableExpSet id γ) := by simp
  have hint (n : Nat) : Integrable (fun x : ℝ => x^n * exp (v * x)) γ :=
    integrable_pow_mul_exp_of_mem_interior_integrableExpSet hvγ n
  have hsq : Integrable (fun x : ℝ => (x - m)^2 * exp (v * x)) γ := by
    have h := ((hint 2).sub ((hint 1).const_mul (2*m))).add ((hint 0).const_mul (m^2))
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [Pi.add_apply,Pi.sub_apply]
    ring
  set N := ∫ x, (x - m)^2 * exp (v * x) ∂γ
  have hnum : (1 - η) * N ≤ ∫ x, (id x - m)^2 * exp (v * id x) ∂nu w := by
    rw [integral_nu hw,← integral_const_mul]
    apply integral_mono (hsq.const_mul (1-η))
    · exact hsq.bdd_mul (c := 1) hw.measurable.aestronglyMeasurable
        (ae_of_all _ fun x => by rw [Real.norm_eq_abs,abs_of_pos (hw.pos x)]; exact hw.upper x)
    · intro x
      simp only [id_eq]
      have := hw.lower x
      have : 0 ≤ (x - m)^2 * exp (v * x) := by positivity
      nlinarith
  -- Under the tilted Gaussian, the second moment about `m` dominates the variance, which is 1.
  have hN : mgf id γ v ≤ N := by
    have hexp : Integrable (fun x : ℝ => exp (v * id x)) γ := integrable_exp_mul_gaussianReal v
    have : IsProbabilityMeasure (γ.tilted (fun x => v * id x)) := isProbabilityMeasure_tilted hexp
    have hvar : Var[id; γ.tilted (fun x => v * id x)] = 1 := by
      rw [variance_tilted_mul hvγ,cgf_gaussian_two]
    have hle := variance_le_expectation_sq (μ := γ.tilted (fun x => v * id x))
      (X := fun x : ℝ => id x - m) (by fun_prop)
    rw [variance_sub_const (by fun_prop),hvar,integral_tilted_mul_eq_mgf] at hle
    have hM := mgf_pos (X := id) (μ := γ) (t := v) hexp
    have he : ∫ x, (exp (v * id x) / mgf id γ v) • ((fun x : ℝ => id x - m)^2) x ∂γ =
        N / mgf id γ v := by
      rw [← integral_div]
      congr 1
      funext x
      simp only [smul_eq_mul,Pi.pow_apply,id_eq]
      field_simp
    rw [he,le_div_iff₀ hM,one_mul] at hle
    exact hle
  have hM := mgf_nu_pos hw v
  have hMle := mgf_nu_le hw v
  have hη := hw.eta_lt_one
  have hN0 : 0 ≤ N := integral_nonneg fun x => by positivity
  rw [le_div_iff₀ hM]
  calc (1 - η) * mgf id (nu w) v ≤ (1 - η) * N := by
        apply mul_le_mul_of_nonneg_left (hMle.trans hN); linarith
    _ ≤ _ := hnum

/-- `Λ(v) - (1-η) v²/2` is convex. -/
theorem curvature_convex (hw : Weight w η) :
    ConvexOn ℝ Set.univ (fun v => cgf id (nu w) v - (1 - η) * v^2/2) := by
  have hΛ : ContDiff ℝ ∞ (cgf id (nu w)) := by
    apply AnalyticOnNhd.contDiff
    have := analyticOnNhd_cgf (X := id) (μ := nu w)
    rwa [integrableExpSet_nu hw,interior_univ] at this
  set G := fun v => cgf id (nu w) v - (1 - η) * v^2/2
  have hG : ContDiff ℝ ∞ G := hΛ.sub (by fun_prop)
  have hG' : ContDiff ℝ ∞ (deriv G) := by
    simpa using ContDiff.iterate_deriv 1 hG
  apply convexOn_univ_of_deriv2_nonneg (hG.differentiable (by simp))
    (hG'.differentiable (by simp))
  intro v
  have hd : deriv G = fun v => deriv (cgf id (nu w)) v - (1 - η) * v := by
    funext x
    simp only [G]
    rw [deriv_fun_sub ((hΛ.differentiable (by simp)) x) (by fun_prop)]
    simp
    ring
  have hd2 : deriv^[2] G v = iteratedDeriv 2 (cgf id (nu w)) v - (1 - η) := by
    rw [Function.iterate_succ_apply',Function.iterate_one,hd,iteratedDeriv_succ,iteratedDeriv_one]
    have hdiff : Differentiable ℝ (deriv (cgf id (nu w))) := by
      have := ContDiff.iterate_deriv 1 hΛ
      simpa using this.differentiable (by simp)
    rw [deriv_fun_sub (hdiff v) (by fun_prop)]
    simp
  rw [hd2]
  linarith [cgf_two_ge hw v]

/-- `L = -log (1 - η)`, the width parameter of the log-weight. -/
noncomputable def L (η : ℝ) : ℝ := -log (1 - η)

theorem L_nonneg (hw : Weight w η) : 0 ≤ L η := by
  unfold L
  have := hw.eta_nonneg
  have := hw.eta_lt_one
  have : log (1 - η) ≤ 0 := log_nonpos (by linarith) (by linarith)
  linarith

theorem log_weight_mem (hw : Weight w η) (x : ℝ) : -L η ≤ log (w x) ∧ log (w x) ≤ 0 := by
  have := hw.eta_lt_one
  refine ⟨?_,log_nonpos (hw.pos x).le (hw.upper x)⟩
  unfold L
  rw [neg_neg]
  exact log_le_log (by linarith) (hw.lower x)

theorem conv_shift (a : ℝ) : ∫ x, w (x + a) ∂γ = conv w a := rfl

private theorem integrable_bounded {f : ℝ → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) :
    Integrable f γ :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]; exact hC x)

/-- Hoeffding's lemma under `w(· + a) dγ`, at the order `t` and at `-1`, cancels the
    first-order terms of the log-weight ratio (PRIVACY.md 4.1, step 3). -/
theorem hoeffding_step (hw : Weight w η) (a b t : ℝ) (ht : 0 ≤ t) :
    log (∫ x, w (x + a) * exp (t * (log (w (x + a)) - log (w (x + b)))) ∂γ) ≤
      (1 + t) * log (conv w a) - t * log (conv w b) + t * (1 + t) * L η ^ 2 / 2 := by
  set w1 := fun x => w (x + a)
  set w2 := fun x => w (x + b)
  have hm1 : Measurable w1 := hw.measurable.comp (measurable_add_const a)
  have hm2 : Measurable w2 := hw.measurable.comp (measurable_add_const b)
  have hp1 (x : ℝ) : 0 < w1 x := hw.pos _
  have hp2 (x : ℝ) : 0 < w2 x := hw.pos _
  set P := γ.tilted (fun x => log (w1 x))
  have hexp (x : ℝ) : exp (log (w1 x)) = w1 x := exp_log (hp1 x)
  have hint1 : Integrable (fun x => exp (log (w1 x))) γ := by
    simp only [hexp]
    exact integrable_bounded hm1 1 (fun x => by rw [abs_of_pos (hp1 x)]; exact hw.upper _)
  have hZ : ∫ x, exp (log (w1 x)) ∂γ = conv w a := by simp only [hexp]; rfl
  have hFa := conv_pos hw a
  have hFb := conv_pos hw b
  have : IsProbabilityMeasure P := isProbabilityMeasure_tilted hint1
  set B := fun x => log (w1 x) - log (w2 x)
  have hmB : Measurable B := (hm1.log).sub hm2.log
  have hBmem (x : ℝ) : B x ∈ Set.Icc (-L η) (L η) := by
    obtain ⟨l1,u1⟩ := log_weight_mem hw (x + a)
    obtain ⟨l2,u2⟩ := log_weight_mem hw (x + b)
    constructor <;> simp only [B,w1,w2] <;> linarith
  have hL := L_nonneg hw
  have hH := hasSubgaussianMGF_of_mem_Icc (μ := P) (X := B) hmB.aemeasurable (ae_of_all _ hBmem)
  have hWidth : (((‖L η - -L η‖₊ / 2)^2 : NNReal) : ℝ) = L η ^ 2 := by
    push_cast
    rw [Real.norm_eq_abs,show L η - -L η = 2 * L η by ring,abs_of_nonneg (by linarith)]
    ring
  set E := ∫ x, B x ∂P
  -- The moment generating function under `P`, rewritten under `γ`.
  have hmgf (s : ℝ) :
      exp (-s * E) / conv w a * ∫ x, w1 x * exp (s * B x) ∂γ ≤ exp (L η ^ 2 * s^2 / 2) := by
    have h := hH.mgf_le s
    rw [hWidth,mgf,integral_tilted] at h
    refine le_trans (le_of_eq ?_) h
    rw [hZ,← integral_const_mul]
    congr 1
    funext x
    rw [hexp,smul_eq_mul,show s * (B x - E) = -s * E + s * B x by ring,exp_add]
    field_simp
  have hi := hmgf t
  have hj := hmgf (-1)
  have hj' : ∫ x, w1 x * exp (-1 * B x) ∂γ = conv w b := by
    rw [← conv_shift b]
    congr 1
    funext x
    simp only [B,neg_one_mul,neg_sub]
    rw [exp_sub,exp_log (hp2 x),exp_log (hp1 x)]
    rw [mul_div_cancel₀ _ (hp1 x).ne']
  rw [hj'] at hj
  set I := ∫ x, w1 x * exp (t * B x) ∂γ
  have hI : 0 < I := by
    apply integral_pos_iff_support_of_nonneg (fun x => (mul_pos (hp1 x) (exp_pos _)).le)
      (integrable_bounded (hm1.mul (hmB.const_mul t).exp) (exp (t * L η)) (fun x => ?_)) |>.mpr
    · simp only [Function.support,ne_eq]
      have : {x | ¬w1 x * exp (t * B x) = 0} = Set.univ := by
        ext x; simp [(hp1 x).ne',(exp_pos _).ne']
      rw [this]
      simp
    · rw [abs_of_pos (mul_pos (hp1 x) (exp_pos _))]
      have h1 := hw.upper (x + a)
      have h2 : exp (t * B x) ≤ exp (t * L η) :=
        exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hBmem x).2 ht)
      have h3 := exp_pos (t * B x)
      calc w1 x * exp (t * B x) ≤ 1 * exp (t * L η) := mul_le_mul h1 h2 h3.le zero_le_one
        _ = _ := one_mul _
  -- Take logarithms of both moment bounds.
  have li := (log_le_log (by positivity) hi)
  have lj := (log_le_log (by positivity) hj)
  rw [log_mul (by positivity) hI.ne',log_div (exp_pos _).ne' hFa.ne',log_exp,log_exp] at li
  rw [log_mul (by positivity) hFb.ne',log_div (exp_pos _).ne' hFa.ne',log_exp,log_exp] at lj
  nlinarith [mul_le_mul_of_nonneg_left lj ht]

/-- The normalized reweighted density `q = φ w / E_φ w` (Lebesgue). -/
noncomputable def density (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  gaussianPDFReal 0 1 z * w z / conv w 0

/-- PRIVACY.md Theorem 4.1, as the unlogged Rényi moment of `q` against `q(· + h)`:
    `D_α ≤ α ((1+η) h² + L²) / 2`. -/
theorem renyi_moment (hw : Weight w η) (h α : ℝ) (hα : 1 < α) :
    ∫⁻ z, ENNReal.ofReal (density w z) ^ α * ENNReal.ofReal (density w (z + h)) ^ (1 - α) ≤
      ENNReal.ofReal (exp (((1 + η) * h^2 + L η ^ 2) / 2 * α * (α - 1))) := by
  obtain ⟨t, rfl⟩ : ∃ t, α = 1 + t := ⟨α - 1, by ring⟩
  have ht : 0 ≤ t := by linarith
  have hc := conv_pos hw 0
  set C := (√(2 * π))⁻¹
  have hC : 0 < C := by positivity
  have hφ (y : ℝ) : gaussianPDFReal 0 1 y = C * exp (-y^2/2) := by
    simp [gaussianPDFReal_def,C]
  have hdens (y : ℝ) :
      density w y = exp (log C + -y^2/2 + log (w y) - log (conv w 0)) := by
    simp only [exp_add,exp_sub,exp_log hC,exp_log (hw.pos y),exp_log hc,density,hφ]
  have hdpos (y : ℝ) : 0 < density w y := by rw [hdens]; exact exp_pos _
  set V := fun z => w z * exp (t * (log (w z) - log (w (z + h))))
  set K := exp ((1 + t) * t * h^2 / 2) / conv w 0
  -- Step 2: tilting.
  have hpt (z : ℝ) :
      ENNReal.ofReal (density w z) ^ (1 + t) * ENNReal.ofReal (density w (z + h)) ^ (1 - (1 + t)) =
        ENNReal.ofReal K * ENNReal.ofReal (gaussianPDFReal 0 1 (z + -(t * h)) * V z) := by
    rw [ENNReal.ofReal_rpow_of_pos (hdpos z),ENNReal.ofReal_rpow_of_pos (hdpos _),
      ← ENNReal.ofReal_mul (rpow_pos_of_pos (hdpos z) _).le,
      ← ENNReal.ofReal_mul (div_pos (exp_pos _) hc).le]
    congr 1
    have hR : K * (gaussianPDFReal 0 1 (z + -(t * h)) * V z) =
        exp ((1 + t) * t * h^2 / 2 - log (conv w 0) + log C + -(z + -(t * h))^2/2 +
          log (w z) + t * (log (w z) - log (w (z + h)))) := by
      simp only [exp_add,exp_sub,exp_log hC,exp_log (hw.pos z),exp_log hc,K,V,hφ]
      ring
    rw [hR,hdens,hdens,← exp_mul,← exp_mul,← exp_add]
    congr 1
    ring
  have hm := hw.measurable
  have hmV : Measurable V :=
    hm.mul (((hm.log).sub (hm.comp (measurable_add_const h)).log).const_mul t).exp
  have hratio (x y : ℝ) : log (w x) - log (w y) ≤ L η := by
    have := log_weight_mem hw x; have := log_weight_mem hw y; linarith
  have hVb (y : ℝ) : |V y| ≤ exp (t * L η) := by
    have hp := hw.pos y
    rw [abs_of_pos (mul_pos hp (exp_pos _))]
    calc V y ≤ 1 * exp (t * L η) :=
          mul_le_mul (hw.upper y) (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hratio _ _) ht))
            (exp_pos _).le zero_le_one
      _ = _ := one_mul _
  set I := ∫ y, V (y + t * h) ∂γ
  have hlin : ∫⁻ z, ENNReal.ofReal (gaussianPDFReal 0 1 (z + -(t * h)) * V z) = ENNReal.ofReal I := by
    let F := fun y => ENNReal.ofReal (gaussianPDFReal 0 1 y * V (y + t * h))
    have hF (z : ℝ) : ENNReal.ofReal (gaussianPDFReal 0 1 (z + -(t * h)) * V z) = F (z + -(t * h)) := by
      simp only [F,neg_add_cancel_right]
    simp only [hF]
    rw [lintegral_add_right_eq_self F (-(t * h))]
    have hg : Measurable (fun y => ENNReal.ofReal (V (y + t * h))) :=
      (hmV.comp (measurable_add_const _)).ennreal_ofReal
    have hγ : ∫⁻ y, ENNReal.ofReal (V (y + t * h)) ∂γ = ∫⁻ y, F y := by
      change ∫⁻ y, ENNReal.ofReal (V (y + t * h)) ∂(gaussianReal 0 1) = _
      rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,lintegral_withDensity_eq_lintegral_mul₀ (f := gaussianPDF 0 1)
        (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable hg.aemeasurable]
      congr 1
      funext y
      simp only [Pi.mul_apply,gaussianPDF_def,F]
      rw [ENNReal.ofReal_mul (gaussianPDFReal_pos 0 1 y one_ne_zero).le]
    rw [← hγ,ofReal_integral_eq_lintegral_ofReal (f := fun y => V (y + t * h))
      (integrable_bounded (hmV.comp (measurable_add_const _)) _ (fun y => hVb _))
      (ae_of_all _ fun y => (mul_pos (hw.pos _) (exp_pos _)).le)]
  rw [lintegral_congr hpt,lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,hlin,
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rcases le_or_gt I 0 with hI | hI
  · exact (mul_nonpos_of_nonneg_of_nonpos (by positivity) hI).trans (exp_pos _).le
  rw [← log_le_iff_le_exp (mul_pos (by positivity) hI),log_mul (by positivity) hI.ne',
    log_div (exp_pos _).ne' hc.ne',log_exp]
  -- Step 3: cancellation.
  have hH := hoeffding_step hw (t * h) ((1 + t) * h) t ht
  have hIeq : I = ∫ x, w (x + t * h) *
      exp (t * (log (w (x + t * h)) - log (w (x + (1 + t) * h)))) ∂γ := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [V]
    rw [show x + t * h + h = x + (1 + t) * h by ring]
  rw [← hIeq,log_conv hw,log_conv hw] at hH
  -- Step 4: convexity.
  have hcv := (curvature_convex hw).2 (Set.mem_univ ((1 + t) * h)) (Set.mem_univ 0)
    (show 0 ≤ t / (1 + t) by positivity) (show 0 ≤ 1 / (1 + t) by positivity)
    (show t / (1 + t) + 1 / (1 + t) = 1 by field_simp; ring)
  simp only [smul_eq_mul,mul_zero,add_zero] at hcv
  rw [show t / (1 + t) * ((1 + t) * h) = t * h by field_simp] at hcv
  have hmul (X Y : ℝ) : (1 + t) * (t / (1 + t) * X + 1 / (1 + t) * Y) = t * X + Y := by
    field_simp
  have key := mul_le_mul_of_nonneg_left hcv (by linarith : (0 : ℝ) ≤ 1 + t)
  rw [hmul] at key
  rw [log_conv hw]
  nlinarith [key,hH]

/-- The normalized density has unit mass. -/
theorem lintegral_density (hw : Weight w η) : ∫⁻ z, ENNReal.ofReal (density w z) = 1 := by
  have hc := conv_pos hw 0
  have hm := hw.measurable
  have hγ : ∫⁻ z, ENNReal.ofReal (density w z) = ∫⁻ z, ENNReal.ofReal (w z / conv w 0) ∂γ := by
    change _ = ∫⁻ z, ENNReal.ofReal (w z / conv w 0) ∂(gaussianReal 0 1)
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,lintegral_withDensity_eq_lintegral_mul₀
      (f := gaussianPDF 0 1) (measurable_gaussianPDFReal 0 1).ennreal_ofReal.aemeasurable
      (hm.div_const _).ennreal_ofReal.aemeasurable]
    congr 1
    funext z
    simp only [Pi.mul_apply,gaussianPDF_def,density]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_pos 0 1 z one_ne_zero).le,mul_div_assoc]
  have hint : Integrable (fun z => w z / conv w 0) γ :=
    integrable_bounded (hm.div_const _) (1 / conv w 0) (fun z => by
      rw [abs_of_pos (div_pos (hw.pos z) hc)]
      exact div_le_div_of_nonneg_right (hw.upper z) hc.le)
  have hconv : ∫ z, w z ∂γ = conv w 0 := by simp [conv]
  rw [hγ,← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun z => (div_pos (hw.pos z) hc).le),integral_div,hconv,div_self hc.ne',
    ENNReal.ofReal_one]

end OpenDPKernels.ReweightedGaussian
