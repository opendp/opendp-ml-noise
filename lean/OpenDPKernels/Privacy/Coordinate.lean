module

public import OpenDPKernels.Privacy.FullSupport
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Positivity
public meta import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! Truncation to the proposal support and Theorem 2.1 for one coordinate
(PRIVACY.md Lemma 5.1, 5.2-5.5): the finite success law is within `ε` of the
full-support law, and `release_moment` bounds the Rényi moments of `release`. -/

open Real ProbabilityTheory MeasureTheory
open scoped ENNReal

namespace OpenDPKernels

open OpenDP

/-! ### Support bridge (PRIVACY.md Lemma 5.1) -/

/-- The Gaussian reference `2^-b² / λ`. -/
noncomputable def gref (b : ℝ) : ℝ≥0∞ := ENNReal.ofReal (lam⁻¹ * exp2Neg (b^2))

/-- `w ≥ e^-L`, so the density dominates `e^-L` times the reference. -/
theorem gref_le (b : ℝ) : gref b ≤ ENNReal.ofReal (exp Lw) * ENNReal.ofReal (dens b) := by
  rw [← ENNReal.ofReal_mul (exp_pos _).le]
  apply ENNReal.ofReal_le_ofReal
  have ht := exp2Neg_pos (b^2)
  have hw := (weight_bounds b).1
  have hb : base b = weight b * exp2Neg (b^2) := by rw [weight,div_mul_cancel₀ _ ht.ne']
  rw [dens_eq,hb]
  have : 1 ≤ exp Lw * weight b := by
    calc (1:ℝ) = exp Lw * exp (-Lw) := by rw [← exp_add,add_neg_cancel,exp_zero]
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (exp_pos _).le
  have hl := inv_pos.mpr lam_pos
  calc lam⁻¹ * exp2Neg (b^2) = lam⁻¹ * exp2Neg (b^2) * 1 := (mul_one _).symm
    _ ≤ lam⁻¹ * exp2Neg (b^2) * (exp Lw * weight b) := mul_le_mul_of_nonneg_left this (by positivity)
    _ = _ := by ring

theorem dens_tail (b : ℝ) (hb : (K:ℝ) + 1 ≤ |b|) : ENNReal.ofReal (dens b) = gref b := by
  rw [gref,dens_eq,base,ite_eq_right (not_lt.mpr hb)]

theorem gref_neg (b : ℝ) : gref (-b) = gref b := by simp [gref]

/-- Lemma 5.1, shift step: `∫_{K+1}^∞ 2^-b² ≤ 2^-(2K+1) ∫_x^∞ 2^-b²` for `0 ≤ x ≤ K`. -/
theorem tail_shift (x : ℝ) (hx0 : 0 ≤ x) (hxK : x ≤ K) :
    ∫⁻ b in Set.Ici ((K:ℝ) + 1), gref b ≤
      ENNReal.ofReal (exp2Neg (2*K+1)) * ∫⁻ b in Set.Ici x, gref b := by
  set s := (K:ℝ) + 1 - x
  have hs : 0 ≤ s := by simp only [s]; linarith
  set F := (Set.Ici ((K:ℝ)+1)).indicator gref
  rw [← lintegral_indicator measurableSet_Ici,← lintegral_indicator measurableSet_Ici,
    ← lintegral_add_right_eq_self F s,← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro b
  simp only [F,Set.indicator_apply,Set.mem_Ici]
  by_cases h1 : (K:ℝ) + 1 ≤ b + s
  · have h2 : x ≤ b := by simp only [s] at h1; linarith
    rw [ite_eq_left h1,ite_eq_left h2,gref,gref,← ENNReal.ofReal_mul (exp2Neg_pos _).le]
    apply ENNReal.ofReal_le_ofReal
    have hsq : exp2Neg ((b+s)^2) = exp2Neg (b^2) * exp2Neg (2*b*s + s^2) := by rw [← exp2Neg_add]; ring_nf
    have hge : 2*K+1 ≤ 2*b*s + s^2 := by simp only [s]; nlinarith
    rw [hsq]
    have := exp2Neg_anti hge
    have := exp2Neg_pos (b^2)
    have := inv_pos.mpr lam_pos
    calc lam⁻¹ * (exp2Neg (b^2) * exp2Neg (2*b*s + s^2)) ≤ lam⁻¹ * (exp2Neg (b^2) * exp2Neg (2*K+1)) := by gcongr
      _ = _ := by ring
  · rw [ite_eq_right h1]
    exact bot_le

theorem gref_reflect (S : Set ℝ) (hS : MeasurableSet S) :
    ∫⁻ b in Neg.neg ⁻¹' S, gref b = ∫⁻ b in S, gref b := by
  rw [← lintegral_indicator (hS.preimage measurable_neg),← lintegral_indicator hS,
    ← lintegral_neg_eq_self (S.indicator gref)]
  congr 1
  funext b
  by_cases h : -b ∈ S <;> simp [h,gref_neg]

/-- `ε = 2^-(2K+1) e^Lw`, i.e. `2^-(2K+1) / (1 - η)` with `1 - η = e^-Lw`. -/
noncomputable def epsK : ℝ := exp2Neg (2*K+1) * exp Lw

/-- Lemma 5.1: truncation to the proposal support removes at most `ε` of each
    output's mass; only the clip atoms lose mass (E1). -/
theorem support_bridge (ψ : ℤ → Fin n) (R C : ℤ) (hE1 : 2 * R ≤ 2^gridBits * K)
    (hCl : -R ≤ C) (hCu : C ≤ R)
    (hhi : ∀ N, R ≤ N → ψ N = ψ R) (hlo : ∀ N, N ≤ -R-1 → ψ N = ψ (-R-1)) (o : Fin n) :
    ∫⁻ b in outSet ψ C o \ proposalSupport, ENNReal.ofReal (dens b) ≤
      ENNReal.ofReal epsK * fullLaw ψ C o := by
  set A := outSet ψ C o
  set D := fun b => ENNReal.ofReal (dens b)
  have hq : (2:ℝ)^gridBits = 2^42 := by norm_num [gridBits]
  have hE : 2 * (R:ℝ) ≤ 2^42 * K := by
    have : ((2 * R : ℤ) : ℝ) ≤ ((2^gridBits * K : ℤ) : ℝ) := by exact_mod_cast hE1
    push_cast at this
    rw [hq] at this
    exact this
  have hCl' : -(R:ℝ) ≤ C := by exact_mod_cast hCl
  have hCu' : (C:ℝ) ≤ R := by exact_mod_cast hCu
  have hA : MeasurableSet A := measurableSet_outSet ψ C o
  have hεD (S : Set ℝ) (hS : MeasurableSet S) :
      ∫⁻ b in S, gref b ≤ ENNReal.ofReal (exp Lw) * ∫⁻ b in S, D b := by
    rw [← lintegral_const_mul _ measurable_dens.ennreal_ofReal]
    exact lintegral_mono fun b => gref_le b
  have hε : ENNReal.ofReal epsK = ENNReal.ofReal (exp2Neg (2*K+1)) * ENNReal.ofReal (exp Lw) := by
    rw [epsK,ENNReal.ofReal_mul (exp2Neg_pos _).le]
  -- Upper clip atom.
  set x : ℝ := ((R:ℝ) - C) / 2^42
  have hx0 : 0 ≤ x := div_nonneg (by linarith) (by positivity)
  have hxK : x ≤ K := by rw [div_le_iff₀ (by positivity)]; linarith
  have hU : ∫⁻ b in A ∩ Set.Ici ((K:ℝ)+1), D b ≤ ENNReal.ofReal epsK * ∫⁻ b in A ∩ Set.Ici x, D b := by
    by_cases hne : (A ∩ Set.Ici ((K:ℝ)+1)).Nonempty
    · obtain ⟨b0,hb0A,hb0⟩ := hne
      have hfl (b : ℝ) (hb : (R:ℝ) ≤ C + 2^42 * b) : ψ (gridFloor C b) = ψ R := by
        apply hhi
        unfold gridFloor
        rw [hq]
        exact Int.le_floor.mpr hb
      have ho : ψ R = o := by
        rw [← hfl b0 (by simp only [Set.mem_Ici] at hb0; nlinarith)]
        exact hb0A
      have hsub : A ∩ Set.Ici x = Set.Ici x := by
        refine Set.inter_eq_right.mpr fun b hb => ?_
        simp only [Set.mem_Ici] at hb
        show ψ (gridFloor C b) = o
        rw [hfl b (by rw [div_le_iff₀ (by positivity)] at hb; linarith),ho]
      calc _ ≤ ∫⁻ b in Set.Ici ((K:ℝ)+1), D b := lintegral_mono_set Set.inter_subset_right
        _ = ∫⁻ b in Set.Ici ((K:ℝ)+1), gref b := by
          apply setLIntegral_congr_fun measurableSet_Ici
          intro b hb
          exact dens_tail b (le_trans hb (le_abs_self b))
        _ ≤ ENNReal.ofReal (exp2Neg (2*K+1)) * ∫⁻ b in Set.Ici x, gref b := tail_shift x hx0 hxK
        _ ≤ ENNReal.ofReal (exp2Neg (2*K+1)) * (ENNReal.ofReal (exp Lw) * ∫⁻ b in Set.Ici x, D b) := by
          gcongr
          exact hεD _ measurableSet_Ici
        _ = _ := by rw [hsub,hε,mul_assoc]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne,Measure.restrict_empty,lintegral_zero_measure]
      exact bot_le
  -- Lower clip atom.
  set x' : ℝ := ((R:ℝ) + C) / 2^42
  have hx0' : 0 ≤ x' := div_nonneg (by linarith) (by positivity)
  have hxK' : x' ≤ K := by rw [div_le_iff₀ (by positivity)]; linarith
  have hL : ∫⁻ b in A ∩ Set.Iic (-((K:ℝ)+1)), D b ≤
      ENNReal.ofReal epsK * ∫⁻ b in A ∩ Set.Iio (-x'), D b := by
    by_cases hne : (A ∩ Set.Iic (-((K:ℝ)+1))).Nonempty
    · obtain ⟨b0,hb0A,hb0⟩ := hne
      have hfl (b : ℝ) (hb : (C:ℝ) + 2^42 * b < -R) : ψ (gridFloor C b) = ψ (-R-1) := by
        apply hlo
        unfold gridFloor
        rw [hq]
        have := Int.floor_lt.mpr (show (C:ℝ) + 2^42 * b < ((-R : ℤ) : ℝ) by push_cast; exact hb)
        omega
      have ho : ψ (-R-1) = o := by
        rw [← hfl b0 (by simp only [Set.mem_Iic] at hb0; nlinarith)]
        exact hb0A
      have hsub : A ∩ Set.Iio (-x') = Set.Iio (-x') := by
        refine Set.inter_eq_right.mpr fun b hb => ?_
        simp only [Set.mem_Iio] at hb
        show ψ (gridFloor C b) = o
        have : b * 2^42 < -(R + C) := by
          rw [show -x' = -((R:ℝ) + C) / 2^42 by ring,lt_div_iff₀ (by positivity)] at hb
          linarith
        rw [hfl b (by linarith),ho]
      have hI : Set.Iic (-((K:ℝ)+1)) = Neg.neg ⁻¹' Set.Ici ((K:ℝ)+1) := by
        ext b; simp [le_neg]
      have hI' : Set.Iio (-x') = Neg.neg ⁻¹' Set.Ioi x' := by
        ext b; simp [lt_neg]
      calc _ ≤ ∫⁻ b in Set.Iic (-((K:ℝ)+1)), D b := lintegral_mono_set Set.inter_subset_right
        _ = ∫⁻ b in Set.Iic (-((K:ℝ)+1)), gref b := by
          apply setLIntegral_congr_fun measurableSet_Iic
          intro b hb
          simp only [Set.mem_Iic] at hb
          exact dens_tail b (by rw [abs_of_neg (by linarith)]; linarith)
        _ = ∫⁻ b in Set.Ici ((K:ℝ)+1), gref b := by rw [hI,gref_reflect _ measurableSet_Ici]
        _ ≤ ENNReal.ofReal (exp2Neg (2*K+1)) * ∫⁻ b in Set.Ici x', gref b := tail_shift x' hx0' hxK'
        _ = ENNReal.ofReal (exp2Neg (2*K+1)) * ∫⁻ b in Set.Iio (-x'), gref b := by
          rw [hI',gref_reflect _ measurableSet_Ioi,setLIntegral_congr Ioi_ae_eq_Ici]
        _ ≤ ENNReal.ofReal (exp2Neg (2*K+1)) * (ENNReal.ofReal (exp Lw) * ∫⁻ b in Set.Iio (-x'), D b) := by
          gcongr
          exact hεD _ measurableSet_Iio
        _ = _ := by rw [hsub,hε,mul_assoc]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne,Measure.restrict_empty,lintegral_zero_measure]
      exact bot_le
  -- Combine the two atoms.
  have hdis : Disjoint (A ∩ Set.Ici x) (A ∩ Set.Iio (-x')) := by
    refine Set.disjoint_left.mpr fun b h1 h2 => ?_
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Iio] at h1 h2
    linarith [h1.2,h2.2]
  calc ∫⁻ b in A \ proposalSupport, D b
      ≤ ∫⁻ b in (A ∩ Set.Ici ((K:ℝ)+1)) ∪ (A ∩ Set.Iic (-((K:ℝ)+1))), D b := by
        apply lintegral_mono_set
        intro b ⟨hbA,hbT⟩
        simp only [proposalSupport,Set.mem_ofPred_eq,not_lt] at hbT
        rcases le_abs'.mp hbT with h | h
        · exact Or.inr ⟨hbA,by simp only [Set.mem_Iic]; linarith⟩
        · exact Or.inl ⟨hbA,h⟩
    _ ≤ (∫⁻ b in A ∩ Set.Ici ((K:ℝ)+1), D b) + ∫⁻ b in A ∩ Set.Iic (-((K:ℝ)+1)), D b :=
        lintegral_union_le D (A ∩ Set.Ici ((K:ℝ)+1)) (A ∩ Set.Iic (-((K:ℝ)+1)))
    _ ≤ ENNReal.ofReal epsK * (∫⁻ b in A ∩ Set.Ici x, D b) +
          ENNReal.ofReal epsK * ∫⁻ b in A ∩ Set.Iio (-x'), D b := add_le_add hU hL
    _ = ENNReal.ofReal epsK * ∫⁻ b in (A ∩ Set.Ici x) ∪ (A ∩ Set.Iio (-x')), D b := by
        rw [lintegral_union (hA.inter measurableSet_Iio) hdis,mul_add]
    _ ≤ ENNReal.ofReal epsK * fullLaw ψ C o := by
        gcongr
        exact lintegral_mono_set (Set.union_subset Set.inter_subset_left Set.inter_subset_left)

/-! ### Theorem 2.1 for one coordinate -/

theorem epsK_pos : 0 < epsK := mul_pos (exp2Neg_pos _) (exp_pos _)

theorem epsK_lt_one : epsK < 1 := by
  have hL : Lw < 1 := by
    have h1 : log 2 < 1 := by have := log_lt_sub_one_of_pos (by norm_num : (0:ℝ) < 2) (by norm_num); linarith
    have h2 : -(1/2:ℝ) < log (1 - 1/2^57) := by
      have := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 1 - 1/2^57)
      have : (1:ℝ) - (1 - 1/2^57)⁻¹ > -(1/2) := by norm_num
      linarith
    have h3 : (2*(K:ℝ)+2)/2^60 + 1/2^48 < 1/2 := by norm_num [K]
    have h4 := log_two_pos
    rw [Lw]
    nlinarith
  have h1 : exp2Neg (2*K+1) ≤ exp2Neg 2 := exp2Neg_anti (by norm_num [K])
  have h2 : exp2Neg 2 = 1/4 := by rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num,exp2Neg_nat]; norm_num
  have h3 : exp Lw < 3 :=
    calc exp Lw < exp 1 := exp_lt_exp.mpr hL
      _ < 3 := by have := exp_one_lt_d9; norm_num at this ⊢; linarith
  have := exp2Neg_pos (2*K+1)
  rw [epsK]
  nlinarith

/-- `L_cap = -log(1 - ε)` (PRIVACY.md 2). -/
noncomputable def Lcap : ℝ := -log (1 - epsK)

theorem Lcap_pos : 0 < Lcap := by
  rw [Lcap,neg_pos]
  exact log_neg (by linarith [epsK_lt_one]) (by linarith [epsK_pos])

/-- Support-restricted mass of an output. -/
noncomputable def truncMass (ψ : ℤ → Fin n) (C : ℤ) (o : Fin n) : ℝ≥0∞ :=
  ∫⁻ b in proposalSupport ∩ outSet ψ C o, ENNReal.ofReal (dens b)

/-- Mass of the proposal support. -/
noncomputable def supportMass : ℝ≥0∞ := ∫⁻ b in proposalSupport, ENNReal.ofReal (dens b)

/-- `P'_C`: the success law of the finite mechanism. -/
noncomputable def truncLaw (ψ : ℤ → Fin n) (C : ℤ) : Law (Fin n) :=
  fun o => truncMass ψ C o / supportMass

theorem fullLaw_total (ψ : ℤ → Fin n) (C : ℤ) : ∑' o, fullLaw ψ C o = 1 := by
  unfold fullLaw
  rw [← lintegral_iUnion (measurableSet_outSet ψ C) (disjoint_outSet ψ C),iUnion_outSet,
    Measure.restrict_univ,lintegral_dens]

theorem truncMass_total (ψ : ℤ → Fin n) (C : ℤ) : ∑' o, truncMass ψ C o = supportMass := by
  unfold truncMass supportMass
  rw [← lintegral_iUnion (fun o => measurableSet_proposalSupport.inter (measurableSet_outSet ψ C o))
    (fun o o' ho => (disjoint_outSet ψ C ho).mono Set.inter_subset_right Set.inter_subset_right),
    ← Set.inter_iUnion,iUnion_outSet,Set.inter_univ]

theorem truncMass_le (ψ : ℤ → Fin n) (C : ℤ) (o : Fin n) : truncMass ψ C o ≤ fullLaw ψ C o :=
  lintegral_mono_set Set.inter_subset_right

theorem truncMass_ge (ψ : ℤ → Fin n) (R C : ℤ) (hE1 : 2 * R ≤ 2^gridBits * K)
    (hCl : -R ≤ C) (hCu : C ≤ R)
    (hhi : ∀ N, R ≤ N → ψ N = ψ R) (hlo : ∀ N, N ≤ -R-1 → ψ N = ψ (-R-1)) (o : Fin n) :
    ENNReal.ofReal (1 - epsK) * fullLaw ψ C o ≤ truncMass ψ C o := by
  have hsplit := lintegral_inter_add_sdiff (μ := volume) (fun b => ENNReal.ofReal (dens b))
    (outSet ψ C o) measurableSet_proposalSupport
  have hb := support_bridge ψ R C hE1 hCl hCu hhi hlo o
  have hF : fullLaw ψ C o ≠ ∞ := fullLaw_ne_top ψ C o
  set X := ∫⁻ b in outSet ψ C o \ proposalSupport, ENNReal.ofReal (dens b)
  have hT : truncMass ψ C o = fullLaw ψ C o - X := by
    refine (ENNReal.sub_eq_of_eq_add (ne_top_of_le_ne_top hF (hb.trans ?_)) ?_).symm
    · calc _ ≤ 1 * fullLaw ψ C o := by
            gcongr
            rw [← ENNReal.ofReal_one]
            exact ENNReal.ofReal_le_ofReal epsK_lt_one.le
        _ = _ := one_mul _
    · rw [truncMass,Set.inter_comm]
      exact hsplit.symm
  rw [hT,ENNReal.ofReal_sub _ epsK_pos.le,ENNReal.ofReal_one,ENNReal.sub_mul (fun _ _ => hF),one_mul]
  exact tsub_le_tsub_left hb _

theorem supportMass_le_one : supportMass ≤ 1 := (setLIntegral_le_lintegral _ _).trans lintegral_dens.le

theorem supportMass_ge (ψ : ℤ → Fin n) (R C : ℤ) (hE1 : 2 * R ≤ 2^gridBits * K)
    (hCl : -R ≤ C) (hCu : C ≤ R)
    (hhi : ∀ N, R ≤ N → ψ N = ψ R) (hlo : ∀ N, N ≤ -R-1 → ψ N = ψ (-R-1)) :
    ENNReal.ofReal (1 - epsK) ≤ supportMass := by
  rw [← truncMass_total ψ C,← mul_one (ENNReal.ofReal _),← fullLaw_total ψ C,← ENNReal.tsum_mul_left]
  exact tsum_le_tsum (truncMass_ge ψ R C hE1 hCl hCu hhi hlo)

theorem release_none (ψ : ℤ → Fin n) (C : ℤ) : release ψ C none = attemptsLaw none := by
  classical
  unfold release Law.push
  rw [tsum_eq_single none]
  · simp [signedLaw]
  · intro y hy
    cases y with
    | none => exact absurd rfl hy
    | some x => simp

/-- The common scale between the success masses of `release` and `truncLaw`. -/
noncomputable def relScale : ℝ≥0∞ := couplingScale * ENNReal.ofReal lam * supportMass

theorem supportMass_ne_top : supportMass ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top supportMass_le_one

theorem release_some_trunc (ψ : ℤ → Fin n) (C : ℤ) (hZ : supportMass ≠ 0) (o : Fin n) :
    release ψ C (some o) = relScale * truncLaw ψ C o := by
  rw [release_some]
  have hI : ∫⁻ b in {b : ℝ | |b| < K + 1 ∧ ψ (gridFloor C b) = o}, ENNReal.ofReal (base b) =
      ENNReal.ofReal lam * truncMass ψ C o := by
    rw [truncMass,← lintegral_const_mul _ measurable_dens.ennreal_ofReal]
    apply lintegral_congr
    intro b
    rw [base_eq,ENNReal.ofReal_mul lam_pos.le]
  rw [hI,show relScale * truncLaw ψ C o =
      couplingScale * (ENNReal.ofReal lam * (supportMass * (truncMass ψ C o / supportMass))) by
    simp only [relScale,truncLaw]; ring,ENNReal.mul_div_cancel hZ supportMass_ne_top]

theorem truncLaw_total (ψ : ℤ → Fin n) (C : ℤ) (hZ : supportMass ≠ 0) : ∑' o, truncLaw ψ C o = 1 := by
  simp only [truncLaw,div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right,truncMass_total,← div_eq_mul_inv,ENNReal.div_self hZ supportMass_ne_top]

theorem release_total (ψ : ℤ → Fin n) (C : ℤ) (hZ : supportMass ≠ 0) : attemptsLaw none + relScale = 1 := by
  have hP := Law.push_probability signedLaw signedLaw_probability
    (Option.map fun x => ψ (gridIndex C x))
  unfold Law.IsProbability at hP
  change ∑' y, release ψ C y = 1 at hP
  have hsplit := (Equiv.optionEquivSumPUnit.{0} (Fin n)).symm.tsum_eq (release ψ C)
  rw [← hsplit,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable] at hP
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,
    release_some_trunc ψ C hZ,release_none] at hP
  rw [ENNReal.tsum_mul_left,truncLaw_total ψ C hZ,mul_one,tsum_fintype,Finset.univ_unique,
    Finset.sum_singleton] at hP
  rw [add_comm]
  exact hP

/-- Per-coordinate privacy parameter `(√ρ_core + L_cap/√2)²` at grid shift `h`. -/
noncomputable def rhoCoord (h : ℝ) : ℝ := (√(((1 + etaK) * h^2 + Lw^2) / 2) + Lcap / √2)^2

/-- PRIVACY.md Theorem 2.1 for one coordinate: the finite release at two aligned
    centers in `[-R, R]`, including its FAIL outcome, for any output map `ψ` of grid
    indices that is constant beyond the clip points. -/
theorem release_moment (ψ : ℤ → Fin n) (R C C' : ℤ) (hE1 : 2 * R ≤ 2^gridBits * K)
    (hC : -R ≤ C ∧ C ≤ R) (hC' : -R ≤ C' ∧ C' ≤ R)
    (hhi : ∀ N, R ≤ N → ψ N = ψ R) (hlo : ∀ N, N ≤ -R-1 → ψ N = ψ (-R-1))
    (α : ℝ) (hα : 1 < α) :
    (∑' o, release ψ C o ^ α * release ψ C' o ^ (1-α)) ≤
      ENNReal.ofReal (exp (rhoCoord (kappa * ((C - C' : ℤ) : ℝ) / 2^gridBits) * α * (α - 1))) := by
  set h := kappa * ((C - C' : ℤ) : ℝ) / 2^gridBits
  have hZge := supportMass_ge ψ R C hE1 hC.1 hC.2 hhi hlo
  have hZ : supportMass ≠ 0 := by
    intro h0
    rw [h0] at hZge
    have : (0:ℝ) < 1 - epsK := by linarith [epsK_lt_one]
    exact absurd (ENNReal.ofReal_pos.mpr this) (by rw [nonpos_iff_eq_zero.mp hZge]; exact lt_irrefl 0)
  have hZr : 0 < supportMass.toReal := ENNReal.toReal_pos hZ supportMass_ne_top
  have hη : 0 ≤ etaK := wz_weight.eta_nonneg
  -- Bridge links.
  have hrat (D : ℤ) (hD : -R ≤ D ∧ D ≤ R) (o : Fin n) :
      (1 - epsK) * (fullLaw ψ D o).toReal ≤ supportMass.toReal * (truncLaw ψ D o).toReal ∧
        supportMass.toReal * (truncLaw ψ D o).toReal ≤ (fullLaw ψ D o).toReal := by
    have hF : fullLaw ψ D o ≠ ∞ := fullLaw_ne_top ψ D o
    have hT : truncMass ψ D o ≠ ∞ := ne_top_of_le_ne_top hF (truncMass_le ψ D o)
    have he : supportMass.toReal * (truncLaw ψ D o).toReal = (truncMass ψ D o).toReal := by
      rw [truncLaw,ENNReal.toReal_div]
      field_simp
    rw [he]
    constructor
    · have := ENNReal.toReal_mono hT (truncMass_ge ψ R D hE1 hD.1 hD.2 hhi hlo o)
      rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by linarith [epsK_lt_one])] at this
    · exact ENNReal.toReal_mono hF (truncMass_le ψ D o)
  have hbr (D : ℤ) (hD : -R ≤ D ∧ D ≤ R) (β : ℝ) (hβ : 1 < β) :=
    ratio_moment (truncLaw ψ D) (fullLaw ψ D) (truncLaw_total ψ D hZ) (fullLaw_total ψ D)
      (1 - epsK) supportMass.toReal (by linarith [epsK_lt_one]) (by linarith [epsK_pos]) hZr
      (hrat D hD) β hβ
  set sb := Lcap / √8
  set sc := √(((1 + etaK) * h^2 + Lw^2) / 2)
  have hsb : 0 < sb := div_pos Lcap_pos (by positivity)
  have hsc : 0 < sc := Real.sqrt_pos.mpr (by have := Lw_pos; positivity)
  have hsb2 : sb^2 = (log (1 - epsK))^2 / 8 := by
    rw [div_pow,Real.sq_sqrt (by norm_num),Lcap,neg_sq]
  have hsc2 : sc^2 = ((1 + etaK) * h^2 + Lw^2) / 2 := Real.sq_sqrt (by positivity)
  have hfin (D : ℤ) (o : Fin n) : fullLaw ψ D o ≠ ∞ := fullLaw_ne_top ψ D o
  -- Hölder chain `P'_C → P_C → P_C' → P'_C'`.
  have chain1 (β : ℝ) (hβ : 1 < β) :=
    renyi_chain (truncLaw ψ C) (fullLaw ψ C) (fullLaw ψ C') sb sc hsb hsc (hfin C)
      (fun γ hγ => by rw [hsb2]; exact (hbr C hC γ hγ).1)
      (fun γ hγ => by rw [hsc2]; exact fullLaw_moment ψ C C' γ hγ) β hβ
  have chain2 := renyi_chain (truncLaw ψ C) (fullLaw ψ C') (truncLaw ψ C') (sb + sc) sb
    (by positivity) hsb (hfin C') chain1 (fun γ hγ => by rw [hsb2]; exact (hbr C' hC' γ hγ).2) α hα
  have hρ : (sb + sc + sb)^2 = rhoCoord h := by
    have h8 : √8 = 2 * √2 := by
      rw [show (8:ℝ) = 2^2 * 2 by norm_num,Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num)]
    simp only [rhoCoord,sb,sc,h8]
    have : (0:ℝ) < √2 := by positivity
    field_simp
    ring
  rw [hρ] at chain2
  -- Common failure.
  have htot := release_total ψ C hZ
  refine renyi_failure (release ψ C) (release ψ C') (truncLaw ψ C) (truncLaw ψ C') (attemptsLaw none) relScale
    _ (ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_self_add htot))
    (ne_top_of_le_ne_top ENNReal.one_ne_top (le_of_le_of_eq le_add_self htot))
    (fun o => by
      rw [truncLaw]
      exact ENNReal.div_ne_top (ne_top_of_le_ne_top (hfin C' o) (truncMass_le ψ C' o)) hZ)
    htot.le ?_ (release_none ψ C) (release_none ψ C') (release_some_trunc ψ C hZ)
    (release_some_trunc ψ C' hZ) α hα chain2
  rw [← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply one_le_exp
  have : 0 ≤ rhoCoord h := sq_nonneg _
  have : 0 ≤ α * (α - 1) := by nlinarith
  nlinarith

end OpenDPKernels
