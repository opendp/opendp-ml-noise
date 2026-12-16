module

public import OpenDPKernels.Privacy.Coordinate
public meta import Mathlib.Algebra.Order.Chebyshev
public meta import Mathlib.Algebra.BigOperators.Ring.Finset
public meta import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-! Privacy of the vector release (PRIVACY.md Theorem 2.1).

In `vectorRelease` (`OpenDPKernels.Spec.Release`) coordinates are independent and the vector is
released only if every coordinate succeeds, and is otherwise a single FAIL. Per-coordinate bounds tensorize, and
Cauchy-Schwarz aggregates them into `ρ(D,d) = (√ρ_core(D,d) + √(d/2) L_cap)²`. -/

open Real
open scoped ENNReal

namespace OpenDPKernels

open OpenDP

/-- Rényi moments of independent coordinates multiply. -/
theorem piLaw_moment [Fintype A] [DecidableEq A] (P Q : Fin d → Law A)
    (hP : ∀ i a, P i a ≠ ∞) (hQ : ∀ i a, Q i a ≠ ∞) (α : ℝ) :
    (∑' v, piLaw P v ^ α * piLaw Q v ^ (1-α)) = ∏ i, ∑' a, P i a ^ α * Q i a ^ (1-α) := by
  simp only [tsum_fintype,piLaw]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [← ENNReal.prod_rpow_of_ne_top (fun i _ => hP i (v i)),
    ← ENNReal.prod_rpow_of_ne_top (fun i _ => hQ i (v i)),← Finset.prod_mul_distrib]

/-- `ρ(D,d)` with the public bound `‖C - C'‖₂ ≤ D_g` in grid units. -/
noncomputable def rhoVec (d : Nat) (Dg : ℝ) : ℝ :=
  (√((1 + etaK) * (kappa * Dg / 2^gridBits)^2 / 2 + d * Lw^2 / 2) + √(d/2) * Lcap)^2

/-- Cauchy-Schwarz aggregation of the per-coordinate parameters. -/
theorem sum_rhoCoord_le (h : Fin d → ℝ) (H : ℝ) (hH : ∑ i, h i ^ 2 ≤ H^2) :
    ∑ i, rhoCoord (h i) ≤ (√((1 + etaK) * H^2 / 2 + d * Lw^2 / 2) + √(d/2) * Lcap)^2 := by
  have hη : 0 ≤ etaK := wz_weight.eta_nonneg
  set a := fun i => √(((1 + etaK) * h i^2 + Lw^2) / 2)
  set c := Lcap / √2
  set S := (1 + etaK) * H^2 / 2 + d * Lw^2 / 2
  have hc : 0 ≤ c := div_nonneg Lcap_pos.le (by positivity)
  have ha2 (i : Fin d) : a i ^ 2 = ((1 + etaK) * h i^2 + Lw^2) / 2 := Real.sq_sqrt (by positivity)
  have hQ : ∑ i, a i ^ 2 ≤ S := by
    simp only [ha2,S]
    rw [← Finset.sum_div,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    have : (1 + etaK) * ∑ i, h i ^ 2 ≤ (1 + etaK) * H^2 := mul_le_mul_of_nonneg_left hH (by linarith)
    linarith
  have hS : 0 ≤ S := le_trans (Finset.sum_nonneg fun i _ => sq_nonneg _) hQ
  have hA0 : 0 ≤ ∑ i, a i := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hA : ∑ i, a i ≤ √d * √S := by
    rw [← Real.sqrt_mul (Nat.cast_nonneg d)]
    apply Real.le_sqrt_of_sq_le
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
    rw [Finset.card_univ,Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_left hQ (Nat.cast_nonneg d))
  have hexp : ∑ i, rhoCoord (h i) = ∑ i, a i ^ 2 + 2 * c * ∑ i, a i + d * c^2 := by
    simp only [rhoCoord]
    change ∑ i, (a i + c)^2 = _
    simp only [add_sq,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_mul,Finset.sum_const,
      Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring
  have hd : √(d/2:ℝ) * Lcap = √d * c := by
    simp only [c]
    rw [Real.sqrt_div (Nat.cast_nonneg d)]
    ring
  rw [hexp,hd]
  have hsS := Real.sq_sqrt hS
  have hsd := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) d)
  have : 0 ≤ √(d:ℝ) := Real.sqrt_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hA (by linarith : (0:ℝ) ≤ 2 * c)]

/-- PRIVACY.md Theorem 2.1: the finite vector mechanism at aligned centers
    `C, C' ∈ [-R,R]^d` with public grid-unit bound `‖C - C'‖₂ ≤ D_g` satisfies
    `D_α ≤ α ρ(D,d)`, with FAIL included exactly. -/
theorem vector_moment (ψ : ℤ → Fin n) (R : ℤ) (hE1 : 2 * R ≤ 2^gridBits * K)
    (hhi : ∀ N, R ≤ N → ψ N = ψ R) (hlo : ∀ N, N ≤ -R-1 → ψ N = ψ (-R-1))
    (C C' : Fin d → ℤ) (hC : ∀ i, -R ≤ C i ∧ C i ≤ R) (hC' : ∀ i, -R ≤ C' i ∧ C' i ≤ R)
    (Dg : ℝ) (hD : ∑ i, (((C i - C' i : ℤ) : ℝ))^2 ≤ Dg^2) (α : ℝ) (hα : 1 < α) :
    (∑' o, vectorRelease ψ C o ^ α * vectorRelease ψ C' o ^ (1-α)) ≤
      ENNReal.ofReal (exp (rhoVec d Dg * α * (α - 1))) := by
  classical
  have hfin (D : ℤ) (o : Option (Fin n)) : release ψ D o ≠ ∞ :=
    Law.point_ne_top _ (release_probability ψ D) o
  have hpush := renyiMoment_push (piLaw fun i => release ψ (C i)) (piLaw fun i => release ψ (C' i))
    (piLaw_probability _ fun i => release_probability ψ (C i))
    (piLaw_probability _ fun i => release_probability ψ (C' i)) allSome α hα
  refine hpush.trans ?_
  rw [piLaw_moment _ _ (fun i => hfin (C i)) (fun i => hfin (C' i))]
  set h := fun i => kappa * ((C i - C' i : ℤ) : ℝ) / 2^gridBits
  calc ∏ i, ∑' o, release ψ (C i) o ^ α * release ψ (C' i) o ^ (1-α)
      ≤ ∏ i, ENNReal.ofReal (exp (rhoCoord (h i) * α * (α - 1))) :=
        Finset.prod_le_prod fun i _ => release_moment ψ R (C i) (C' i) hE1 (hC i) (hC' i) hhi hlo α hα
    _ = ENNReal.ofReal (exp ((∑ i, rhoCoord (h i)) * α * (α - 1))) := by
        rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => (exp_pos _).le),← Real.exp_sum,
          Finset.sum_mul,Finset.sum_mul]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        apply exp_le_exp.mpr
        have hH : ∑ i, h i ^ 2 ≤ (kappa * Dg / 2^gridBits)^2 := by
          simp only [h,div_pow,mul_pow,← Finset.sum_div,← Finset.mul_sum]
          gcongr
        have := sum_rhoCoord_le h _ hH
        have : 0 ≤ α * (α - 1) := by nlinarith
        rw [rhoVec,mul_assoc,mul_assoc]
        exact mul_le_mul_of_nonneg_right (by assumption) this

/-- Theorem 2.1 for the index map followed by any output encoding `out`
    (in particular the binary32 release `RN_f32(h I)`). -/
theorem vector_moment_outIndex (out : ℤ → Fin n) (R : ℤ) (t : Nat) (hR : 0 ≤ R)
    (hE1 : 2 * R ≤ 2^gridBits * K)
    (C C' : Fin d → ℤ) (hC : ∀ i, -R ≤ C i ∧ C i ≤ R) (hC' : ∀ i, -R ≤ C' i ∧ C' i ≤ R)
    (Dg : ℝ) (hD : ∑ i, (((C i - C' i : ℤ) : ℝ))^2 ≤ Dg^2) (α : ℝ) (hα : 1 < α) :
    (∑' o, vectorRelease (fun N => out (outIndex R t N)) C o ^ α *
        vectorRelease (fun N => out (outIndex R t N)) C' o ^ (1-α)) ≤
      ENNReal.ofReal (exp (rhoVec d Dg * α * (α - 1))) :=
  vector_moment _ R hE1 (fun N hN => by simp only [outIndex_hi R t hR N hN])
    (fun N hN => by simp only [outIndex_lo R t hR N hN]) C C' hC hC' Dg hD α hα

/-! ### A rational privacy parameter -/

theorem Lw_le : Lw ≤ 1/2^41 := by
  have h1 := log_two_lt_d9
  have h2 : -log (1 - 1/2^57) ≤ (1/2^57) / (1 - 1/2^57) := by
    have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1 - 1/2^57)
    have e : (1:ℝ) - (1 - 1/2^57)⁻¹ = -((1/2^57) / (1 - 1/2^57)) := by field_simp; ring
    linarith
  have h3 : (0:ℝ) ≤ (2*K+2)/2^60 + 1/2^48 := by positivity
  rw [Lw]
  have : log 2 * ((2*K+2)/2^60 + 1/2^48) ≤ 0.6931471808 * ((2*K+2)/2^60 + 1/2^48) :=
    mul_le_mul_of_nonneg_right h1.le h3
  have h4 : (0.6931471808:ℝ) * ((2*K+2)/2^60 + 1/2^48) + (1/2^57) / (1 - 1/2^57) ≤ 1/2^41 := by
    norm_num [K]
  linarith

theorem etaK_le : etaK ≤ Lw := by
  have := add_one_le_exp (-Lw)
  simp only [etaK]
  linarith

theorem exp_Lw_lt : exp Lw < 3 :=
  calc exp Lw < exp 1 := exp_lt_exp.mpr (Lw_le.trans_lt (by norm_num))
    _ < 3 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith

theorem Lcap_le : Lcap ≤ 1/2^64 := by
  have he : epsK ≤ 3/2^66 := by
    have h1 : exp2Neg (2*K+1) ≤ exp2Neg 66 := exp2Neg_anti (by norm_num [K])
    have h2 : exp2Neg 66 = 1/2^66 := by
      rw [show (66:ℝ) = ((66:ℕ):ℝ) by norm_num,exp2Neg_nat]; norm_num
    rw [epsK]
    have := exp_Lw_lt
    have := exp2Neg_pos (2*K+1)
    have := exp_pos Lw
    nlinarith
  have hpos := epsK_pos
  have hl := Real.one_sub_inv_le_log_of_pos (by linarith : (0:ℝ) < 1 - epsK)
  have e : (1:ℝ) - (1 - epsK)⁻¹ = -(epsK / (1 - epsK)) := by
    have : (1:ℝ) - epsK ≠ 0 := by linarith
    field_simp
    ring
  rw [Lcap]
  have : epsK / (1 - epsK) ≤ 1/2^64 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

/-- Rational upper bound of `ρ(D,d)` for public `d` and grid-unit bound `D̂`, using
    `(x+y)² ≤ (1+τ)x² + (1+1/τ)y²` with `τ = 2^-20`, `κ² = 2 ln 2 < 2·0.6931471808`,
    `η ≤ L ≤ 2^-41` and `L_cap ≤ 2^-64`. -/
def rhoHat (d : Nat) (Dhat : ℚ) : ℚ :=
  (1 + 1/2^20) * ((1 + 1/2^41) * (2 * 0.6931471808) * Dhat^2 / 2^85 + d / 2^83) +
    (1 + 2^20) * d / 2^129

theorem rhoVec_le (d : Nat) (Dhat : ℚ) (h0 : 0 ≤ Dhat) : rhoVec d Dhat ≤ rhoHat d Dhat := by
  have hη := etaK_le
  have hη0 : 0 ≤ etaK := wz_weight.eta_nonneg
  have hL := Lw_le
  have hL0 := Lw_pos
  have hc := Lcap_le
  have hc0 := Lcap_pos
  have hk : kappa^2 ≤ 2 * 0.6931471808 := by rw [kappa_sq]; linarith [log_two_lt_d9]
  have hD : (0:ℝ) ≤ Dhat := by exact_mod_cast h0
  set S := (1 + etaK) * (kappa * (Dhat:ℝ) / 2^gridBits)^2 / 2 + d * Lw^2 / 2
  have hS0 : 0 ≤ S := by positivity
  have hS : S ≤ (1 + 1/2^41) * (2 * 0.6931471808) * (Dhat:ℝ)^2 / 2^85 + d / 2^83 := by
    simp only [S,gridBits]
    have h1 : (1 + etaK) * kappa^2 ≤ (1 + 1/2^41) * (2 * 0.6931471808) :=
      mul_le_mul (by linarith) hk (sq_nonneg _) (by norm_num)
    have h2 : Lw^2 ≤ (1/2^41)^2 := pow_le_pow_left₀ hL0.le hL 2
    have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have e1 : (1 + etaK) * (kappa * (Dhat:ℝ) / 2^42)^2 / 2 = (1 + etaK) * kappa^2 * (Dhat:ℝ)^2 / 2^85 := by
      ring
    rw [e1]
    have : (1 + etaK) * kappa^2 * (Dhat:ℝ)^2 ≤ (1 + 1/2^41) * (2 * 0.6931471808) * (Dhat:ℝ)^2 :=
      mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have : (d:ℝ) * Lw^2 / 2 ≤ d / 2^83 := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith
    have : (1 + etaK) * kappa^2 * (Dhat:ℝ)^2 / 2^85 ≤ (1 + 1/2^41) * (2 * 0.6931471808) * (Dhat:ℝ)^2 / 2^85 :=
      div_le_div_of_nonneg_right (by assumption) (by norm_num)
    linarith
  set y := √((d:ℝ)/2) * Lcap
  have hy : y^2 ≤ d / 2^129 := by
    simp only [y]
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    have : Lcap^2 ≤ (1/2^64)^2 := pow_le_pow_left₀ hc0.le hc 2
    have hd0 : (0:ℝ) ≤ d := Nat.cast_nonneg d
    have : (d:ℝ)/2 * Lcap^2 ≤ d/2 * (1/2^64)^2 := mul_le_mul_of_nonneg_left this (by positivity)
    have e : (d:ℝ)/2 * (1/2^64)^2 = d / 2^129 := by ring
    linarith
  have hsq : rhoVec d Dhat = (√S + y)^2 := rfl
  have hxy : (√S + y)^2 ≤ (1 + 1/2^20) * S + (1 + 2^20) * y^2 := by
    have hs := Real.sq_sqrt hS0
    nlinarith [sq_nonneg (√S / 2^10 - y * 2^10)]
  rw [hsq]
  refine hxy.trans ?_
  push_cast [rhoHat]
  have : (1 + 2^20 : ℝ) * y^2 ≤ (1 + 2^20) * (d / 2^129) := mul_le_mul_of_nonneg_left hy (by norm_num)
  have : (1 + 1/2^20 : ℝ) * S ≤ (1 + 1/2^20) * ((1 + 1/2^41) * (2 * 0.6931471808) * (Dhat:ℝ)^2 / 2^85 + d / 2^83) :=
    mul_le_mul_of_nonneg_left hS (by norm_num)
  linarith

/-- Theorem 2.1 as an OpenDP zCDP guarantee with the rational parameter `ρ̂`. -/
theorem vector_zCDP (out : ℤ → Fin n) (R : ℤ) (t : Nat) (hR : 0 ≤ R)
    (hE1 : 2 * R ≤ 2^gridBits * K)
    (C C' : Fin d → ℤ) (hC : ∀ i, -R ≤ C i ∧ C i ≤ R) (hC' : ∀ i, -R ≤ C' i ∧ C' i ≤ R)
    (Dhat : ℚ) (h0 : 0 ≤ Dhat) (hD : ∑ i, (((C i - C' i : ℤ) : ℝ))^2 ≤ (Dhat:ℝ)^2) :
    ZCDP.Holds (rhoHat d Dhat) (vectorRelease (fun N => out (outIndex R t N)) C)
      (vectorRelease (fun N => out (outIndex R t N)) C') := by
  have hfin (D : Fin d → ℤ) (o : Option (Fin d → Fin n)) :
      vectorRelease (fun N => out (outIndex R t N)) D o ≠ ∞ :=
    Law.point_ne_top _ (vectorRelease_probability _ D) o
  refine ⟨by unfold rhoHat; positivity,fun o => ⟨hfin C o,hfin C' o⟩,fun α hα => ?_⟩
  refine (vector_moment_outIndex out R t hR hE1 C C' hC hC' Dhat hD α hα).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply exp_le_exp.mpr
  have : 0 ≤ α * (α - 1) := by nlinarith
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_right (rhoVec_le d Dhat h0) this

end OpenDPKernels
