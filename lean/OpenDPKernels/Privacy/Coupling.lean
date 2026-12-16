module

public import OpenDPKernels.Spec.Release
public import OpenDPKernels.Privacy.ReweightedGaussian
public import OpenDP.Measures
public import OpenDP.Measures.RenyiChain
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Positivity
public meta import Mathlib.MeasureTheory.Function.Floor

@[expose] public section

/-! The coupling behind the privacy of one coordinate (PRIVACY.md 1.4, 6.1).
The privacy proof of `release` (defined in `OpenDPKernels.Spec.Release`) continues in
`OpenDPKernels.Privacy.FullSupport` and `OpenDPKernels.Privacy.Coordinate`.

Binary coordinates `b` carry the proportional K2 density `base`, which is
`2^-k² G_k(J)` on the cell `(k,J)` of `|b|` and `2^-b²` beyond `K+1`; the
multiplicative weight `base / 2^-b²` lies in `[e^-L, 1]` by Lemmas L1-L3. -/

open Real ProbabilityTheory
open scoped ENNReal

namespace OpenDPKernels

open OpenDP

/-- The shell `k = ⌊|b|⌋`. -/
noncomputable def shellOf (b : ℝ) : Nat := ⌊|b|⌋₊

/-- The 60-bit cell `J = ⌊2^60 frac|b|⌋`. -/
noncomputable def cellOf (b : ℝ) : Nat := ⌊2^60 * (|b| - shellOf b)⌋₊

/-- Proportional K2 density in binary coordinates, extended by `2^-b²` from `K+1`. -/
noncomputable def base (b : ℝ) : ℝ :=
  if |b| < K + 1 then exp2Neg ((shellOf b ^ 2 : Nat) : ℝ) * accReal (shellOf b) (cellOf b)
  else exp2Neg (b^2)

/-- The multiplicative weight `w(b) = base(b) / 2^-b²`. -/
noncomputable def weight (b : ℝ) : ℝ := base b / exp2Neg (b^2)

/-- `L = ln 2 ((2K+2) 2^-60 + 2^-48) - log(1 - 2^-57)` (PRIVACY.md 1.4). -/
noncomputable def Lw : ℝ := log 2 * ((2*K+2)/2^60 + 1/2^48) - log (1 - 1/2^57)

theorem exp2Neg_eq_exp (y : ℝ) : exp2Neg y = exp (-(log 2 * y)) := by
  rw [exp2Neg,rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  ring_nf

/-- The position of `|b|` inside its cell. -/
theorem cell_bounds (b : ℝ) :
    ((cellOf b : Nat) : ℝ) / 2^60 ≤ |b| - shellOf b ∧ |b| - shellOf b < cellTop (cellOf b) ∧
      0 ≤ |b| - shellOf b ∧ |b| - shellOf b < 1 ∧ cellOf b < 2^60 := by
  have h0 : (shellOf b : ℝ) ≤ |b| := Nat.floor_le (abs_nonneg b)
  have h1 : |b| < shellOf b + 1 := Nat.lt_floor_add_one _
  set u := |b| - shellOf b
  have hu0 : 0 ≤ u := by simp only [u]; linarith
  have hu1 : u < 1 := by simp only [u]; linarith
  have hJ0 : ((cellOf b : Nat) : ℝ) ≤ 2^60 * u := Nat.floor_le (by positivity)
  have hJ1 : 2^60 * u < (cellOf b : Nat) + 1 := Nat.lt_floor_add_one _
  refine ⟨by rw [div_le_iff₀ (by positivity)]; linarith,
    by unfold cellTop; rw [lt_div_iff₀ (by positivity)]; linarith,hu0,hu1,?_⟩
  have : ((cellOf b : Nat) : ℝ) < 2^60 := by linarith
  exact_mod_cast this

theorem shellOf_le (b : ℝ) (hb : |b| < K + 1) : shellOf b ≤ K := by
  have h0 : (shellOf b : ℝ) ≤ |b| := Nat.floor_le (abs_nonneg b)
  have : (shellOf b : ℝ) < K + 1 := by linarith
  exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)

/-- `2^-b² = 2^-k² f_k(u)` with `u = |b| - k`. -/
theorem exp2Neg_sq (b : ℝ) :
    exp2Neg (b^2) = exp2Neg ((shellOf b ^ 2 : Nat) : ℝ) * idealAccept (shellOf b) (|b| - shellOf b) := by
  rw [idealAccept,← exp2Neg_add]
  congr 1
  push_cast
  rw [← sq_abs b]
  ring

/-- Lemmas L1-L3 give `e^-L ≤ w ≤ 1` on the whole line. -/
theorem weight_bounds (b : ℝ) : exp (-Lw) ≤ weight b ∧ weight b ≤ 1 := by
  have hpos (y : ℝ) := exp2Neg_pos y
  unfold weight base
  split
  · rename_i hb
    rw [exp2Neg_sq b,mul_div_mul_left _ _ (hpos _).ne']
    obtain ⟨cl,ch,u0,u1,_⟩ := cell_bounds b
    set k := shellOf b
    set J := cellOf b
    set u := |b| - k
    have hk : (k : ℝ) ≤ K := by exact_mod_cast shellOf_le b hb
    have hi : 0 < idealAccept k u := hpos _
    obtain ⟨al,ah⟩ := accReal_bounds k J
    have hu : idealAccept k (cellTop J) ≤ idealAccept k u := idealAccept_anti k u0 ch.le
    constructor
    · rw [le_div_iff₀ hi]
      refine le_trans ?_ al
      -- `f_k(u) ≤ f_k(u_hi) 2^((2K+2) 2^-60)`.
      have htop : cellTop J ≤ 1 := by
        unfold cellTop
        rw [div_le_one (by positivity)]
        have := cell_bounds b
        have : ((J : Nat) : ℝ) + 1 ≤ 2^60 := by exact_mod_cast this.2.2.2.2
        exact this
      have hdiff : cellTop J - u ≤ 1/2^60 := by
        unfold cellTop
        rw [div_le_iff₀ (by positivity)] at cl
        rw [sub_le_iff_le_add,div_add' _ _ _ (by positivity),div_le_iff₀ (by positivity)]
        linarith
      have hgap : 2*k*cellTop J + cellTop J^2 ≤ 2*k*u + u^2 + (2*K+2)/2^60 := by
        have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
        nlinarith
      have hf : idealAccept k u * exp2Neg ((2*K+2)/2^60) ≤ idealAccept k (cellTop J) := by
        unfold idealAccept
        rw [← exp2Neg_add]
        exact exp2Neg_anti hgap
      have hL : exp (-Lw) = exp2Neg ((2*K+2)/2^60) * exp2Neg (1/2^48) * (1 - 1/2^57) := by
        rw [exp2Neg_eq_exp,exp2Neg_eq_exp,← exp_add,Lw,show (1:ℝ) - 1/2^57 = exp (log (1 - 1/2^57))
          from (exp_log (by norm_num)).symm,← exp_add,log_exp]
        congr 1
        ring
      rw [hL]
      calc _ = (idealAccept k u * exp2Neg ((2*K+2)/2^60)) * exp2Neg (1/2^48) * (1 - 1/2^57) := by ring
        _ ≤ idealAccept k (cellTop J) * exp2Neg (1/2^48) * (1 - 1/2^57) := by
          gcongr
          exact (hpos _).le
    · rw [div_le_one hi]
      exact ah.trans hu
  · rw [div_self (hpos _).ne']
    constructor
    · rw [exp_le_one_iff,neg_nonpos,Lw]
      have h1 : log (1 - 1/2^57) ≤ 0 := log_nonpos (by norm_num) (by norm_num)
      have h2 : 0 ≤ log 2 := log_nonneg (by norm_num)
      have : (0:ℝ) ≤ (2*K+2)/2^60 + 1/2^48 := by positivity
      nlinarith
    · exact le_rfl

/-! ### Unit cells of the coupling -/

theorem fine_eq (b : ℝ) : ⌊2^60 * |b|⌋₊ = 2^60 * shellOf b + cellOf b := by
  have h0 : ((2^60 * shellOf b : Nat) : ℝ) ≤ 2^60 * |b| := by
    rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    gcongr
    exact Nat.floor_le (abs_nonneg b)
  have hc : cellOf b = ⌊2^60 * |b| - ((2^60 * shellOf b : Nat) : ℝ)⌋₊ := by
    unfold cellOf
    congr 1
    push_cast
    ring
  rw [hc,Nat.floor_sub_natCast]
  have : 2^60 * shellOf b ≤ ⌊2^60 * |b|⌋₊ := Nat.le_floor h0
  omega

/-- The set of `b` drawn from proposal `(k,J)` with sign `S` (`S` is `0 ≤ b`). -/
def cellSet (x : (Nat × Nat) × Bool) : Set ℝ :=
  {b | shellOf b = x.1.1 ∧ cellOf b = x.1.2 ∧ decide (0 ≤ b) = x.2}

theorem mem_cellSet (k J : Nat) (S : Bool) (hJ : J < 2^60) (b : ℝ) :
    b ∈ cellSet ((k,J),S) ↔ decide (0 ≤ b) = S ∧
      ((2^60 * k + J : Nat) : ℝ) ≤ 2^60 * |b| ∧ 2^60 * |b| < ((2^60 * k + J : Nat) : ℝ) + 1 := by
  rw [← Nat.floor_eq_iff (by positivity),fine_eq]
  simp only [cellSet,Set.mem_ofPred_eq]
  have hc := (cell_bounds b).2.2.2.2
  constructor
  · rintro ⟨h1,h2,h3⟩
    exact ⟨h3,by rw [h1,h2]⟩
  · rintro ⟨h3,h⟩
    refine ⟨?_,?_,h3⟩ <;> omega

theorem cellSet_empty (k J : Nat) (S : Bool) (hJ : 2^60 ≤ J) : cellSet ((k,J),S) = ∅ := by
  ext b
  simp only [cellSet,Set.mem_ofPred_eq,Set.mem_empty_iff_false,iff_false]
  have := (cell_bounds b).2.2.2.2
  omega

theorem measurable_shellOf : Measurable shellOf :=
  Nat.measurable_floor.comp (continuous_abs.measurable)

theorem measurable_cellOf : Measurable cellOf :=
  Nat.measurable_floor.comp (measurable_const.mul
    ((continuous_abs.measurable).sub (measurable_from_nat.comp measurable_shellOf)))

/-- The cell, shell and sign of `b`. -/
noncomputable def cellIndex (b : ℝ) : (Nat × Nat) × Bool := ((shellOf b,cellOf b),decide (0 ≤ b))

theorem measurable_cellIndex : Measurable cellIndex := by
  have hd : Measurable fun b : ℝ => decide (0 ≤ b) := by
    refine measurable_to_countable' fun x => ?_
    cases x
    · convert measurableSet_Iio (a := (0:ℝ)) using 1; ext b; simp
    · convert measurableSet_Ici (a := (0:ℝ)) using 1; ext b; simp
  exact (measurable_shellOf.prodMk measurable_cellOf).prodMk hd

theorem cellSet_eq (x : (Nat × Nat) × Bool) : cellSet x = cellIndex ⁻¹' {x} := by
  ext b
  obtain ⟨⟨k,J⟩,S⟩ := x
  simp [cellSet,cellIndex,and_assoc]

theorem measurableSet_cellSet (x : (Nat × Nat) × Bool) : MeasurableSet (cellSet x) := by
  rw [cellSet_eq]
  exact measurable_cellIndex (measurableSet_singleton x)

theorem volume_cellSet (k J : Nat) (S : Bool) (hJ : J < 2^60) :
    MeasureTheory.volume (cellSet ((k,J),S)) = ENNReal.ofReal (1/2^60) := by
  set m : ℝ := ((2^60 * k + J : Nat) : ℝ)
  have hm : 0 ≤ m := Nat.cast_nonneg _
  set lo : ℝ := if S then m/2^60 else -((m+1)/2^60)
  have hsub : Set.Ioo lo (lo + 1/2^60) ⊆ cellSet ((k,J),S) := by
    intro b ⟨h1,h2⟩
    rw [mem_cellSet k J S hJ]
    cases S
    · simp only [lo,Bool.false_eq_true,ite_false] at h1 h2
      have hb : b < 0 := by
        have : -((m+1)/2^60) + 1/2^60 = -(m/2^60) := by ring
        have : -(m/2^60) ≤ 0 := by have := div_nonneg hm (by positivity : (0:ℝ) ≤ 2^60); linarith
        linarith
      rw [abs_of_neg hb]
      refine ⟨by simp [hb],?_,?_⟩
      · have : b * 2^60 < -m := by
          rw [← lt_div_iff₀ (by positivity)]; linarith [show -((m+1)/2^60) + 1/2^60 = -m/2^60 by ring]
        linarith
      · have : -(m+1) < b * 2^60 := by
          rw [← div_lt_iff₀ (by positivity)]; linarith [show -((m+1)/2^60) = -(m+1)/2^60 by ring]
        linarith
    · simp only [lo,ite_true] at h1 h2
      have hb : 0 ≤ b := le_trans (by positivity) h1.le
      rw [abs_of_nonneg hb]
      refine ⟨by simp [hb],?_,?_⟩
      · rw [div_lt_iff₀ (by positivity)] at h1; linarith
      · have : b * 2^60 < m + 1 := by
          rw [← lt_div_iff₀ (by positivity)]; linarith [show m/2^60 + 1/2^60 = (m+1)/2^60 by ring]
        linarith
  have hsup : cellSet ((k,J),S) ⊆ Set.Icc lo (lo + 1/2^60) := by
    intro b hb
    rw [mem_cellSet k J S hJ] at hb
    obtain ⟨hs,h1,h2⟩ := hb
    cases S
    · simp only [decide_eq_false_iff_not,not_le] at hs
      rw [abs_of_neg hs] at h1 h2
      simp only [lo,Bool.false_eq_true,ite_false]
      constructor
      · rw [show -((m+1)/2^60) = -(m+1)/2^60 by ring,div_le_iff₀ (by positivity)]; linarith
      · rw [show -((m+1)/2^60) + 1/2^60 = -m/2^60 by ring,le_div_iff₀ (by positivity)]; linarith
    · simp only [decide_eq_true_eq] at hs
      rw [abs_of_nonneg hs] at h1 h2
      simp only [lo,ite_true]
      constructor
      · rw [div_le_iff₀ (by positivity)]; linarith
      · rw [show m/2^60 + 1/2^60 = (m+1)/2^60 by ring,le_div_iff₀ (by positivity)]; linarith
  apply le_antisymm
  · refine (MeasureTheory.measure_mono hsup).trans ?_
    rw [Real.volume_Icc,add_sub_cancel_left]
  · refine le_trans ?_ (MeasureTheory.measure_mono hsub)
    rw [Real.volume_Ioo,add_sub_cancel_left]

/-! ### The per-coordinate mechanism and its coupling (PRIVACY.md 1.3, 1.4, 6.1) -/

/-- The continuous grid position `C + 2^q b`, rounded down. -/
noncomputable def gridFloor (C : ℤ) (b : ℝ) : ℤ := ⌊(C : ℝ) + 2^gridBits * b⌋

/-- Lemma 6.1: off the grid points, the continuous index is the finite one. -/
theorem gridFloor_eq (C : ℤ) (x : (Nat × Nat) × Bool) (b : ℝ) (hb : b ∈ cellSet x)
    (hn : ∀ n : ℤ, 2^gridBits * b ≠ n) : gridFloor C b = gridIndex C x := by
  obtain ⟨⟨k,J⟩,S⟩ := x
  have hJ : J < 2^60 := by
    have := (cell_bounds b).2.2.2.2
    rw [hb.2.1] at this
    exact this
  rw [mem_cellSet k J S hJ] at hb
  obtain ⟨hs,h1,h2⟩ := hb
  set D : Nat := 2^42 * k + J / 2^18
  have hd := Nat.div_add_mod J (2^18)
  have hm := Nat.mod_lt J (show 0 < 2^18 by norm_num)
  have hD1 : 2^18 * D ≤ 2^60 * k + J := by omega
  have hD2 : 2^60 * k + J + 1 ≤ 2^18 * (D + 1) := by omega
  have r1 : ((2:ℝ)^18) * D ≤ 2^60 * |b| := by
    have : ((2^18 * D : Nat) : ℝ) ≤ ((2^60 * k + J : Nat) : ℝ) := by exact_mod_cast hD1
    push_cast at this h1 ⊢
    linarith
  have r2 : 2^60 * |b| < ((2:ℝ)^18) * (D + 1) := by
    have : ((2^60 * k + J + 1 : Nat) : ℝ) ≤ ((2^18 * (D + 1) : Nat) : ℝ) := by exact_mod_cast hD2
    push_cast at this h2 ⊢
    linarith
  have hD : ((gridIndex C ((k,J),S) : ℤ) : ℝ) = if S then C + D else C - D - 1 := by
    simp only [gridIndex,gridBits,D]
    split <;> push_cast <;> ring
  have e : (2:ℝ)^60 * |b| = 2^18 * (2^42 * |b|) := by ring
  rw [e] at r1 r2
  have q1 : (D : ℝ) ≤ 2^42 * |b| := le_of_mul_le_mul_left r1 (by positivity)
  have q2 : 2^42 * |b| < (D : ℝ) + 1 := lt_of_mul_lt_mul_left r2 (by positivity)
  unfold gridFloor
  rw [Int.floor_eq_iff,hD,gridBits]
  cases S
  · simp only [decide_eq_false_iff_not,not_le] at hs
    rw [abs_of_neg hs] at q1 q2
    have hne : (2:ℝ)^42 * b ≠ -(D : ℝ) := by
      have := hn (-(D : ℤ))
      push_cast at this
      exact this
    have : (2:ℝ)^42 * b < -(D : ℝ) := lt_of_le_of_ne (by linarith) hne
    simp only [Bool.false_eq_true,ite_false]
    push_cast
    constructor <;> linarith
  · simp only [decide_eq_true_eq] at hs
    rw [abs_of_nonneg hs] at q1 q2
    simp only [ite_true]
    push_cast
    constructor <;> linarith

open MeasureTheory

theorem abs_lt_iff_shellOf_le (b : ℝ) : |b| < K + 1 ↔ shellOf b ≤ K := by
  constructor
  · exact shellOf_le b
  · intro h
    have h1 : |b| < shellOf b + 1 := Nat.lt_floor_add_one _
    have : (shellOf b : ℝ) ≤ K := by exact_mod_cast h
    linarith

theorem grid_null : volume {b : ℝ | ∃ n : ℤ, 2^gridBits * b = n} = 0 := by
  refine Set.Countable.measure_zero ?_ volume
  have : {b : ℝ | ∃ n : ℤ, 2^gridBits * b = n} = Set.range (fun n : ℤ => (n : ℝ) / 2^gridBits) := by
    ext b
    simp only [Set.mem_ofPred_eq,Set.mem_range]
    constructor
    · rintro ⟨n,hn⟩
      exact ⟨n,by rw [← hn]; field_simp⟩
    · rintro ⟨n,rfl⟩
      exact ⟨n,by field_simp⟩
  rw [this]
  exact Set.countable_range _

theorem measurable_exp2Neg_sq : Measurable fun b : ℝ => exp2Neg (b^2) := by
  unfold exp2Neg
  exact measurable_const.pow (by fun_prop)

/-- The proposal support `|b| < K + 1`. -/
def proposalSupport : Set ℝ := {b | |b| < K + 1}

theorem measurableSet_proposalSupport : MeasurableSet proposalSupport :=
  measurableSet_lt continuous_abs.measurable measurable_const

theorem measurable_base : Measurable base := by
  have h1 : Measurable fun b : ℝ => exp2Neg ((shellOf b ^ 2 : Nat) : ℝ) * accReal (shellOf b) (cellOf b) := by
    set g : Nat × Nat → ℝ := fun kJ => exp2Neg ((kJ.1^2 : Nat) : ℝ) * accReal kJ.1 kJ.2 with hg
    have hm : Measurable g := measurable_of_countable g
    have := hm.comp (measurable_shellOf.prodMk measurable_cellOf)
    exact this
  exact Measurable.ite measurableSet_proposalSupport h1 measurable_exp2Neg_sq

/-- On an accepted cell the density is the constant `2^-k² G_k(J)`. -/
theorem lintegral_cellSet (k J : Nat) (S : Bool) (hk : k ≤ K) (hJ : J < 2^60) :
    ∫⁻ b in cellSet ((k,J),S), ENNReal.ofReal (base b) =
      ENNReal.ofReal (exp2Neg ((k^2 : Nat) : ℝ) * accReal k J) * ENNReal.ofReal (1/2^60) := by
  rw [← volume_cellSet k J S hJ,← setLIntegral_const]
  apply setLIntegral_congr_fun (measurableSet_cellSet _)
  intro b hb
  have hs : shellOf b = k := hb.1
  have hc : cellOf b = J := hb.2.1
  have hlt : |b| < K + 1 := (abs_lt_iff_shellOf_le b).mpr (hs ▸ hk)
  simp only [base,hlt,ite_true,hs,hc]

/-- The coupling scale `Σ_{i<M} (1-s)^i / 4`. -/
noncomputable def couplingScale : ℝ≥0∞ := (∑ i ∈ Finset.range M, (1 - success)^i) * 2⁻¹ * 2⁻¹

/-- PRIVACY.md 1.4 and Lemma 6.1: each success mass of the finite mechanism is a
    fixed multiple of the K2 density integrated over the output's preimage. -/
theorem release_some (ψ : ℤ → Out) (C : ℤ) (o : Out) :
    release ψ C (some o) = couplingScale *
      ∫⁻ b in {b : ℝ | |b| < K + 1 ∧ ψ (gridFloor C b) = o}, ENNReal.ofReal (base b) := by
  classical
  set G : Set ((Nat × Nat) × Bool) := {x | x.1.1 ≤ K ∧ ψ (gridIndex C x) = o}
  set f := fun b => ENNReal.ofReal (base b)
  -- Replace the floor by the finite index off a null set.
  have hae : {b : ℝ | |b| < K + 1 ∧ ψ (gridFloor C b) = o} =ᵐ[volume] cellIndex ⁻¹' G := by
    have hz := measure_eq_zero_iff_ae_notMem.mp grid_null
    filter_upwards [hz] with b hb
    have hn : ∀ n : ℤ, 2^gridBits * b ≠ n := fun n h => hb ⟨n,h⟩
    have he := gridFloor_eq C (cellIndex b) b (by rw [cellSet_eq]; rfl) hn
    simp only [G,cellIndex,Set.mem_preimage,Set.mem_ofPred_eq,abs_lt_iff_shellOf_le,he]
  rw [setLIntegral_congr hae]
  have hG : MeasurableSet (cellIndex ⁻¹' G) := measurable_cellIndex (Set.to_countable G).measurableSet
  have hcell (x : (Nat × Nat) × Bool) : MeasurableSet (cellIndex ⁻¹' {x}) :=
    measurable_cellIndex (measurableSet_singleton x)
  have hsplit : ∫⁻ b in cellIndex ⁻¹' G, f b =
      ∑' x, if x ∈ G then ∫⁻ b in cellIndex ⁻¹' {x}, f b else 0 := by
    rw [← lintegral_indicator hG]
    have hpt (b : ℝ) : (cellIndex ⁻¹' G).indicator f b =
        ∑' x, if x ∈ G then (cellIndex ⁻¹' {x}).indicator f b else 0 := by
      rw [tsum_eq_single (cellIndex b)]
      · by_cases h : cellIndex b ∈ G <;> simp [h,Set.indicator]
      · intro x hx
        have : b ∉ cellIndex ⁻¹' {x} := fun h => hx h.symm
        simp [this]
    simp only [hpt]
    rw [lintegral_tsum]
    · apply tsum_congr
      intro x
      split
      · exact lintegral_indicator (hcell x) f
      · exact lintegral_zero
    · intro x
      split
      · exact ((ENNReal.measurable_ofReal.comp (measurable_base)).indicator (hcell x)).aemeasurable
      · exact aemeasurable_const
  rw [hsplit,← ENNReal.tsum_mul_left]
  -- The finite side, summed over accepted proposals.
  have hfin : release ψ C (some o) =
      ∑' x, if ψ (gridIndex C x) = o then attemptsLaw (some x.1) * 2⁻¹ else 0 := by
    unfold release Law.push
    rw [← (Option.some_injective _).tsum_eq]
    · apply tsum_congr
      intro c
      by_cases h : ψ (gridIndex C c) = o <;> simp [h,signedLaw]
    · intro y hy
      cases y with
      | none => simp at hy
      | some x => exact ⟨x,rfl⟩
  rw [hfin]
  apply tsum_congr
  rintro ⟨⟨k,J⟩,S⟩
  simp only [G,Set.mem_ofPred_eq]
  by_cases hJ : J < 2^60
  · by_cases hk : k ≤ K
    · by_cases ho : ψ (gridIndex C ((k,J),S)) = o
      · simp only [hk,ho,and_self,ite_true]
        rw [← cellSet_eq,lintegral_cellSet k J S hk hJ,attemptsLaw_some,acceptedMass]
        simp only [hk,hJ,and_self,ite_true]
        have h2 : (2:ℝ≥0∞)⁻¹ = ENNReal.ofReal 2⁻¹ := by
          rw [ENNReal.ofReal_inv_of_pos (by norm_num),ENNReal.ofReal_ofNat]
        have e1 : ENNReal.ofReal ((2:ℝ)^(k^2+1))⁻¹ = ENNReal.ofReal (exp2Neg ((k^2 : Nat) : ℝ)) * 2⁻¹ := by
          rw [exp2Neg_nat,h2,← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [pow_succ]
          field_simp
        have e2 : ENNReal.ofReal ((2:ℝ)^60)⁻¹ = ENNReal.ofReal (1/2^60) := by rw [one_div]
        rw [shellMass_eq,inv_two_pow_60,acceptance_eq,e1,e2,ENNReal.ofReal_mul (exp2Neg_pos _).le,couplingScale]
        ring
      · simp [ho]
    · have : attemptsLaw (some (k,J)) = 0 := by
        rw [attemptsLaw_some,acceptedMass,ite_eq_right (fun h => hk h.1),zero_mul]
      simp [hk,this]
  · have h1 : attemptsLaw (some (k,J)) = 0 := by
      rw [attemptsLaw_some,acceptedMass,ite_eq_right (fun h => hJ h.2),zero_mul]
    have h2 : cellIndex ⁻¹' {((k,J),S)} = ∅ := by
      rw [← cellSet_eq,cellSet_empty k J S (not_lt.mp hJ)]
    simp [h1,h2]

end OpenDPKernels
