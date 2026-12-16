module

public import OpenDPKernels.Spec.Certificate
public meta import Mathlib.Analysis.SpecialFunctions.Pow.Real
public meta import Mathlib.Analysis.SpecialFunctions.Log.Basic
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.FieldSimp
public meta import Mathlib.Tactic.Positivity
public meta import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public meta import Mathlib.Algebra.BigOperators.Field
public meta import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section

/-! Analytic meaning of the integer certificate (K2-LAW.md section 2).

The enclosure lemma is proved once for every input; the fixed checks of
`OpenDPKernels.Spec.Certificate` then give the certified factor bounds and Lemma L2. -/

namespace OpenDPKernels

open OpenDP

/-- `2^(-y)`. -/
noncomputable def exp2Neg (y : ℝ) : ℝ := (2:ℝ)^(-y)

theorem exp2Neg_pos (y : ℝ) : 0 < exp2Neg y := Real.rpow_pos_of_pos (by norm_num) _

theorem exp2Neg_add (x y : ℝ) : exp2Neg (x+y) = exp2Neg x * exp2Neg y := by
  unfold exp2Neg
  rw [neg_add,Real.rpow_add (by norm_num)]

theorem exp2Neg_zero : exp2Neg 0 = 1 := by simp [exp2Neg]

theorem exp2Neg_le_one {y : ℝ} (hy : 0 ≤ y) : exp2Neg y ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)

theorem exp2Neg_anti {x y : ℝ} (h : x ≤ y) : exp2Neg y ≤ exp2Neg x :=
  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)

theorem exp2Neg_nat (n : Nat) : exp2Neg n = ((2:ℝ)^n)⁻¹ := by
  unfold exp2Neg
  rw [Real.rpow_neg (by norm_num),Real.rpow_natCast]

/-- `1 - y ≤ 2^(-y)` for `y ≥ 0`. -/
theorem one_sub_le_exp2Neg {y : ℝ} (hy : 0 ≤ y) : 1 - y ≤ exp2Neg y := by
  have hlog : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)
    linarith
  unfold exp2Neg
  rw [Real.rpow_def_of_pos (by norm_num)]
  have h := Real.add_one_le_exp (Real.log 2 * -y)
  nlinarith [mul_le_mul_of_nonneg_right hlog hy]

private theorem rootScale_real : (rootScale : ℝ) = 2^200 := by norm_num [rootScale]

private theorem rootScale_pos : (0 : ℝ) < rootScale := by rw [rootScale_real]; positivity

private theorem all_range' {p : Nat → Bool} {a n i : Nat}
    (h : (List.range' a n).all p = true) (hi : a ≤ i) (hn : i < a + n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range'_1.mpr ⟨hi,hn⟩)

private theorem all_range {p : Nat → Bool} {n i : Nat}
    (h : (List.range n).all p = true) (hn : i < n) : p i = true :=
  List.all_eq_true.mp h i (List.mem_range.mpr hn)

/-- `l_i/rootScale ≤ 2^(-1/2^i) ≤ h_i/rootScale`. -/
theorem root_bounds (i : Nat) (hi : i ≤ 48) :
    ((root i).1 : ℝ) / rootScale ≤ exp2Neg (1/2^i) ∧ exp2Neg (1/2^i) ≤ ((root i).2 : ℝ) / rootScale := by
  induction i with
  | zero =>
    rw [root_zero]
    have : ((rootScale/2 : Nat) : ℝ) = (rootScale : ℝ)/2 := by
      rw [Nat.cast_div (by norm_num [rootScale]) (by norm_num)]
      norm_num
    simp only [this,pow_zero,div_one,exp2Neg,Real.rpow_neg_one]
    constructor <;> field_simp [rootScale_pos.ne'] <;> rfl
  | succ i ih =>
    obtain ⟨hl,hh⟩ := ih (by omega)
    have hc := all_range' roots_ok (i := i+1) (by omega) (by omega)
    simp only [Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel] at hc
    obtain ⟨cl,ch⟩ := hc
    have cl' : ((root (i+1)).1 : ℝ) * (root (i+1)).1 ≤ rootScale * (root i).1 := by exact_mod_cast cl
    have ch' : (rootScale : ℝ) * (root i).2 ≤ (root (i+1)).2 * (root (i+1)).2 := by exact_mod_cast ch
    have hsq : exp2Neg (1/2^(i+1)) * exp2Neg (1/2^(i+1)) = exp2Neg (1/2^i) := by
      rw [← exp2Neg_add]
      congr 1
      rw [pow_succ]
      field_simp
      ring
    have hx := exp2Neg_pos (1/2^(i+1))
    have hS := rootScale_pos
    constructor
    · by_contra hlt
      push Not at hlt
      have h1 : exp2Neg (1/2^(i+1)) * exp2Neg (1/2^(i+1)) < ((root (i+1)).1 : ℝ)/rootScale * ((root (i+1)).1/rootScale) :=
        mul_self_lt_mul_self hx.le hlt
      rw [hsq,div_mul_div_comm,lt_div_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ hS] at hl
      nlinarith
    · by_contra hlt
      push Not at hlt
      have h0 : (0 : ℝ) ≤ (root (i+1)).2 / rootScale := by positivity
      have h1 : ((root (i+1)).2 : ℝ)/rootScale * ((root (i+1)).2/rootScale) < exp2Neg (1/2^(i+1)) * exp2Neg (1/2^(i+1)) :=
        mul_self_lt_mul_self h0 hlt
      rw [hsq,div_mul_div_comm,div_lt_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ hS] at hh
      nlinarith

private theorem floor_le_real (a b : Nat) (_hb : 0 < b) : ((a / b : Nat) : ℝ) ≤ (a : ℝ) / b :=
  Nat.cast_div_le

private theorem real_le_ceil (a b : Nat) (hb : 0 < b) : (a : ℝ) / b ≤ (((a + b - 1) / b : Nat) : ℝ) := by
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  have h := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  have : a ≤ (a + b - 1) / b * b := by
    rw [Nat.mul_comm]
    omega
  exact_mod_cast this

private theorem floor_step (a c W : Nat) (hW : 0 < W) :
    ((a * c / W : Nat) : ℝ) ≤ (a : ℝ) * c / W ∧ (a : ℝ) * c / W < ((a * c / W : Nat) : ℝ) + 1 := by
  have h1 := floor_le_real (a * c) W hW
  push_cast at h1
  refine ⟨h1,?_⟩
  rw [div_lt_iff₀ (by exact_mod_cast hW)]
  have h := Nat.lt_div_mul_add (a := a * c) hW
  have : a * c < (a * c / W + 1) * W := by rw [Nat.add_mul,Nat.one_mul]; exact h
  exact_mod_cast this

/-- Enclosure soundness of `fracBounds`. -/
theorem fracBounds_bounds (b f : Nat) (hb48 : b ≤ 48) :
    ((fracBounds b f).1 : ℝ) / rootScale ≤ exp2Neg ((f % 2^b : Nat) / 2^b) ∧
      exp2Neg ((f % 2^b : Nat) / 2^b) ≤ ((fracBounds b f).2 : ℝ) / rootScale := by
  induction b generalizing f with
  | zero => simp [fracBounds,rootScale_pos.ne',Nat.mod_one,exp2Neg_zero]
  | succ b ih =>
    obtain ⟨hl,hh⟩ := ih (f/2) (by omega)
    have hmod : f % 2^(b+1) = f % 2 + 2 * (f / 2 % 2^b) := by
      rw [pow_succ',Nat.mod_mul]
    have hv : exp2Neg ((f % 2^(b+1) : Nat) / 2^(b+1)) =
        exp2Neg ((f / 2 % 2^b : Nat) / 2^b) * exp2Neg ((f % 2 : Nat) / 2^(b+1)) := by
      rw [← exp2Neg_add,hmod]
      congr 1
      push_cast
      rw [pow_succ]
      field_simp
      ring
    have hS := rootScale_pos
    obtain ⟨rl,rh⟩ := root_bounds (b+1) (by omega)
    have h0 := exp2Neg_pos ((f / 2 % 2^b : Nat) / 2^b)
    rcases Nat.mod_two_eq_zero_or_one f with h | h
    · simp only [fracBounds,h,zero_ne_one,ite_false]
      rw [hv,h]
      simpa [exp2Neg_zero] using And.intro hl hh
    · simp only [fracBounds,h,ite_true]
      rw [hv,h]
      have hr : exp2Neg (((1 : Nat) : ℝ) / 2^(b+1)) = exp2Neg (1/2^(b+1)) := by norm_num
      rw [hr]
      constructor
      · calc
          _ ≤ ((fracBounds b (f/2)).1 * (root (b+1)).1 : ℝ) / rootScale / rootScale := by
            gcongr
            exact_mod_cast floor_le_real _ _ (by norm_num [rootScale])
          _ = ((fracBounds b (f/2)).1 : ℝ) / rootScale * (((root (b+1)).1 : ℝ) / rootScale) := by
            field_simp
          _ ≤ _ := mul_le_mul hl rl (by positivity) h0.le
      · calc
          _ ≤ ((fracBounds b (f/2)).2 : ℝ) / rootScale * (((root (b+1)).2 : ℝ) / rootScale) :=
            mul_le_mul hh rh (exp2Neg_pos _).le (by positivity)
          _ = ((fracBounds b (f/2)).2 * (root (b+1)).2 : ℝ) / rootScale / rootScale := by
            field_simp
          _ ≤ _ := by
            gcongr
            have := real_le_ceil ((fracBounds b (f/2)).2 * (root (b+1)).2) rootScale (by norm_num [rootScale])
            push_cast at this ⊢
            exact this

/-- Enclosure soundness: `lo/rootScale ≤ 2^(-num/2^bits) ≤ hi/rootScale`. -/
theorem exp2Bounds_bounds (num bits : Nat) (hb : bits ≤ 48) :
    ((exp2Bounds num bits).1 : ℝ) / rootScale ≤ exp2Neg (num / 2^bits) ∧
      exp2Neg (num / 2^bits) ≤ ((exp2Bounds num bits).2 : ℝ) / rootScale := by
  obtain ⟨hl,hh⟩ := fracBounds_bounds bits (num % 2^bits) hb
  rw [Nat.mod_mod] at hl hh
  have hsplit : exp2Neg ((num : ℝ) / 2^bits) =
      ((2:ℝ)^(num / 2^bits))⁻¹ * exp2Neg ((num % 2^bits : Nat) / 2^bits) := by
    rw [← exp2Neg_nat,← exp2Neg_add]
    congr 1
    have h := Nat.div_add_mod num (2^bits)
    have h' : (num : ℝ) = 2^bits * ((num / 2^bits : Nat) : ℝ) + ((num % 2^bits : Nat) : ℝ) := by
      exact_mod_cast h.symm
    rw [h']
    field_simp
  have hS := rootScale_pos
  have hP : (0 : ℝ) < 2^(num / 2^bits) := by positivity
  rw [hsplit]
  unfold exp2Bounds
  simp only
  constructor
  · calc
      _ ≤ ((fracBounds bits (num % 2^bits)).1 : ℝ) / 2^(num / 2^bits) / rootScale := by
        gcongr
        have := floor_le_real (fracBounds bits (num % 2^bits)).1 (2^(num / 2^bits)) (by positivity)
        push_cast at this
        exact this
      _ = ((2:ℝ)^(num / 2^bits))⁻¹ * (((fracBounds bits (num % 2^bits)).1 : ℝ) / rootScale) := by
        field_simp
      _ ≤ _ := by gcongr
  · calc
      _ ≤ ((2:ℝ)^(num / 2^bits))⁻¹ * (((fracBounds bits (num % 2^bits)).2 : ℝ) / rootScale) := by gcongr
      _ = ((fracBounds bits (num % 2^bits)).2 : ℝ) / 2^(num / 2^bits) / rootScale := by
        field_simp
      _ ≤ _ := by
        gcongr
        have := real_le_ceil (fracBounds bits (num % 2^bits)).2 (2^(num / 2^bits)) (by positivity)
        push_cast at this
        exact this

/-- The certified factors: `0 ≤ 2^(-d/16^t) - C[t,d]/2^64 < 2^-63`. -/
theorem chunk_bounds (t d : Nat) (ht : 1 ≤ t ∧ t ≤ 12) (hd : 1 ≤ d ∧ d ≤ 15) :
    (chunk t d : ℝ) / 2^64 ≤ exp2Neg (d / 16^t) ∧ exp2Neg (d / 16^t) < ((chunk t d : ℝ) + 2) / 2^64 := by
  have hc := all_range' (all_range' factors_ok (i := t) ht.1 (by omega)) (i := d) hd.1 (by omega)
  simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨hl,hh⟩ := exp2Bounds_bounds d (4*t) (by omega)
  have h16 : ((2:ℝ)^(4*t)) = 16^t := by rw [pow_mul]; norm_num
  rw [show ((2:ℝ)^(4*t)) = 2^(4*t) from rfl,h16] at hl hh
  have hS : (rootScale : ℝ) = 2^136 * 2^64 := by rw [rootScale_real]; norm_num
  have cl : (chunk t d : ℝ) * 2^136 ≤ (exp2Bounds d (4*t)).1 := by exact_mod_cast hc.1
  have ch : ((exp2Bounds d (4*t)).2 : ℝ) < (chunk t d + 2) * 2^136 := by exact_mod_cast hc.2
  rw [hS] at hl hh
  constructor
  · rw [div_le_iff₀ (by positivity)] at hl ⊢
    nlinarith
  · rw [le_div_iff₀ (by positivity)] at hh
    rw [lt_div_iff₀ (by positivity)]
    nlinarith

def chunksBelow : Bool :=
  (List.range' 1 12).all fun t => (List.range' 1 15).all fun d => decide (chunk t d < 2^64)

theorem chunksBelow_ok : chunksBelow = true := by decide +kernel

theorem chunk_lt (t d : Nat) (ht : 1 ≤ t ∧ t ≤ 12) (hd : 1 ≤ d ∧ d ≤ 15) :
    chunk t d < 2^64 :=
  decide_eq_true_eq.mp (all_range' (all_range' chunksBelow_ok (i := t) ht.1 (by omega))
    (i := d) hd.1 (by omega))

/-- The digit prefix `r div 2^(48-4t)`. -/
theorem digit_prefix (r t : Nat) (ht : t < 12) :
    r / 2^(48-4*(t+1)) = 16 * (r / 2^(48-4*t)) + digit r (t+1) := by
  have h : 2^(48-4*t) = 2^(48-4*(t+1)) * 16 := by
    rw [show 48-4*t = (48-4*(t+1)) + 4 by omega,pow_add]
    norm_num
  rw [digit,h,← Nat.div_div_eq_div_mul,Nat.div_add_mod]

/-- One rounded multiplication by a certified factor loses less than two units. -/
private theorem mul_step (acc c : Nat) {P a e : ℝ} (hl : (acc : ℝ) ≤ P) (hh : P ≤ acc + e)
    (hacc : (acc : ℝ) ≤ 2^63) (cl : (c : ℝ) / 2^64 ≤ a) (ch : a < ((c : ℝ) + 2) / 2^64)
    (ha0 : 0 < a) (ha1 : a ≤ 1) :
    ((acc * c / 2^64 : Nat) : ℝ) ≤ P * a ∧ P * a ≤ ((acc * c / 2^64 : Nat) : ℝ) + (e + 2) := by
  obtain ⟨hfl,hfl2⟩ := floor_step acc c (2^64) (by positivity)
  have hW : ((2^64 : Nat) : ℝ) = 2^64 := by norm_num
  rw [hW] at hfl hfl2
  have hacc0 : (0 : ℝ) ≤ acc := Nat.cast_nonneg _
  constructor
  · calc
      _ ≤ (acc : ℝ) * c / 2^64 := hfl
      _ ≤ (acc : ℝ) * a := by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left cl hacc0
      _ ≤ P * a := mul_le_mul_of_nonneg_right hl ha0.le
  · have e1 : P * a ≤ (acc + e) * a := mul_le_mul_of_nonneg_right hh ha0.le
    have e2 : (acc : ℝ) * a ≤ acc * c / 2^64 + acc * 2 / 2^64 := by
      have := mul_le_mul_of_nonneg_left ch.le hacc0
      rw [add_div,mul_add] at this
      rw [mul_div_assoc,mul_div_assoc]
      exact this
    have e3 : (acc : ℝ) * 2 / 2^64 ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith
    nlinarith

/-- Lemma L2: `E ≤ 2^63 2^-r < E + 24` with `r = r48/2^48`. -/
theorem pow2Neg_bounds (r : Nat) (hr : r < 2^48) :
    (pow2Neg r : ℝ) ≤ 2^63 * exp2Neg (r / 2^48) ∧ 2^63 * exp2Neg (r / 2^48) ≤ pow2Neg r + 24 := by
  have inv (t : Nat) (ht : t ≤ 12) :
      (pow2NegUpTo r t : ℝ) ≤ 2^63 * exp2Neg ((r / 2^(48-4*t) : Nat) / 16^t) ∧
        2^63 * exp2Neg ((r / 2^(48-4*t) : Nat) / 16^t) ≤ pow2NegUpTo r t + 2*t := by
    induction t with
    | zero =>
      have h0 : r / 2^(48-4*0) = 0 := Nat.div_eq_of_lt (by simpa using hr)
      rw [h0]
      simp [pow2NegUpTo,exp2Neg_zero]
      norm_num
    | succ t ih =>
      obtain ⟨hl,hh⟩ := ih (by omega)
      have hp := digit_prefix r t (by omega)
      set p := r / 2^(48-4*t)
      set a := exp2Neg ((digit r (t+1) : ℝ) / 16^(t+1))
      have hsplit : exp2Neg ((r / 2^(48-4*(t+1)) : Nat) / 16^(t+1)) = exp2Neg ((p : ℝ) / 16^t) * a := by
        rw [← exp2Neg_add,hp]
        congr 1
        push_cast
        rw [pow_succ]
        field_simp
      have hP1 : exp2Neg ((p : ℝ) / 16^t) ≤ 1 := exp2Neg_le_one (by positivity)
      have hacc : (pow2NegUpTo r t : ℝ) ≤ 2^63 := hl.trans (by nlinarith [exp2Neg_pos ((p : ℝ) / 16^t)])
      have ha1 : a ≤ 1 := exp2Neg_le_one (by positivity)
      have ha0 : 0 < a := exp2Neg_pos _
      rw [hsplit]
      simp only [pow2NegUpTo,pow2NegStep]
      split_ifs with hd
      · have : a = 1 := by simp [a,hd,exp2Neg_zero]
        rw [this,mul_one]
        push_cast
        constructor <;> linarith
      · have hd' : 1 ≤ digit r (t+1) ∧ digit r (t+1) ≤ 15 := ⟨by omega,by
          have := Nat.mod_lt (r / 2^(48-4*(t+1))) (show 0 < 16 by norm_num)
          simp only [digit]; omega⟩
        obtain ⟨cl,ch⟩ := chunk_bounds (t+1) (digit r (t+1)) ⟨by omega,by omega⟩ hd'
        have hmain := mul_step (pow2NegUpTo r t) (chunk (t+1) (digit r (t+1))) hl hh hacc cl ch ha0 ha1
        rw [← mul_assoc]
        refine ⟨hmain.1,hmain.2.trans (le_of_eq ?_)⟩
        rw [Nat.cast_add,Nat.cast_one]
        ring
  obtain ⟨hl,hh⟩ := inv 12 le_rfl
  have : r / 2^(48-4*12) = r := by norm_num
  rw [this] at hl hh
  have h16 : ((16:ℝ)^12) = 2^48 := by norm_num
  rw [h16] at hl hh
  show (pow2NegUpTo r 12 : ℝ) ≤ _ ∧ _ ≤ (pow2NegUpTo r 12 : ℝ) + 24
  exact ⟨hl,by push_cast at hh; linarith⟩

private theorem ceil_lt_real (a b : Nat) (hb : 0 < b) :
    (((a + b - 1) / b : Nat) : ℝ) < (a : ℝ) / b + 1 := by
  have h1 := floor_le_real (a + b - 1) b hb
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h2 : ((a + b - 1 : Nat) : ℝ) < a + b := by
    have : a + b - 1 < a + b := by omega
    exact_mod_cast this
  calc
    _ ≤ ((a + b - 1 : Nat) : ℝ) / b := h1
    _ < ((a : ℝ) + b) / b := by gcongr
    _ = _ := by field_simp

/-- The ideal fractional acceptance `f_k(u) = 2^-(2ku+u^2)`. -/
noncomputable def idealAccept (k : Nat) (u : ℝ) : ℝ := exp2Neg (2*k*u + u^2)

theorem idealAccept_anti (k : Nat) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) : idealAccept k v ≤ idealAccept k u := by
  unfold idealAccept
  apply exp2Neg_anti
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith

/-- Upper end `u_hi = (J+1)/2^60` of cell J. -/
noncomputable def cellTop (J : Nat) : ℝ := ((J : ℝ) + 1) / 2^60

/-- Lemma L1 (second part): `x(u_hi) ≤ x/2^48 < x(u_hi) + 2^-48`. -/
theorem exponent_bounds (k J : Nat) :
    2*k*cellTop J + cellTop J^2 ≤ (exponent k J : ℝ) / 2^48 ∧
      (exponent k J : ℝ) / 2^48 < 2*k*cellTop J + cellTop J^2 + 1/2^48 := by
  set N := 2*k*(J+1)*2^60 + (J+1)*(J+1)
  have hN : (N : ℝ) / 2^72 / 2^48 = 2*k*cellTop J + cellTop J^2 := by
    simp only [N,cellTop]
    push_cast
    field_simp
    ring
  have hx : exponent k J = (N + 2^72 - 1) / 2^72 := rfl
  have h1 := real_le_ceil N (2^72) (by positivity)
  have h2 := ceil_lt_real N (2^72) (by positivity)
  rw [← hx] at h1 h2
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h1 h2
  rw [← hN]
  constructor
  · exact div_le_div_of_nonneg_right h1 (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    have : ((N : ℝ) / 2^72 / 2^48 + 1/2^48) * 2^48 = (N : ℝ) / 2^72 + 1 := by field_simp
    rw [this]
    exact h2

/-- The exact acceptance probability `G_k(J) = E / 2^(n+63)` as a real. -/
noncomputable def accReal (k J : Nat) : ℝ :=
  ((threshold k J).2 : ℝ) / 2^((threshold k J).1 + 63)

theorem accReal_split (k J : Nat) :
    accReal k J = ((pow2Neg (exponent k J % 2^48) : ℝ) / 2^63) * exp2Neg ((exponent k J / 2^48 : Nat) : ℝ) := by
  rw [accReal,exp2Neg_nat,threshold,pow_add]
  field_simp

theorem exp2Neg_exponent (k J : Nat) :
    exp2Neg ((exponent k J : ℝ) / 2^48) =
      exp2Neg ((exponent k J / 2^48 : Nat) : ℝ) * exp2Neg (((exponent k J % 2^48 : Nat) : ℝ) / 2^48) := by
  rw [← exp2Neg_add]
  congr 1
  have h := Nat.div_add_mod (exponent k J) (2^48)
  have h' : (exponent k J : ℝ) = 2^48 * ((exponent k J / 2^48 : Nat) : ℝ) +
      ((exponent k J % 2^48 : Nat) : ℝ) := by exact_mod_cast h.symm
  rw [h']
  field_simp

/-- Lemma L3: `(1-2^-57) 2^-(2^-48) f_k(u_hi) ≤ G_k(J) ≤ f_k(u_hi)`. -/
theorem accReal_bounds (k J : Nat) :
    idealAccept k (cellTop J) * exp2Neg (1/2^48) * (1 - 1/2^57) ≤ accReal k J ∧
      accReal k J ≤ idealAccept k (cellTop J) := by
  set x := exponent k J
  set r := x % 2^48
  obtain ⟨xl,xh⟩ := exponent_bounds k J
  obtain ⟨el,eh⟩ := pow2Neg_bounds r (Nat.mod_lt _ (by positivity))
  have hsplit := accReal_split k J
  have htwo := exp2Neg_exponent k J
  set a := exp2Neg ((x / 2^48 : Nat) : ℝ)
  set b := exp2Neg ((r : ℝ) / 2^48)
  have ha := exp2Neg_pos ((x / 2^48 : Nat) : ℝ)
  have hb1 : b ≤ 1 := exp2Neg_le_one (by positivity)
  have hbh : 1/2 ≤ b := by
    have hr : (r : ℝ) / 2^48 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact_mod_cast (Nat.mod_lt x (by positivity)).le
    have h := exp2Neg_anti hr
    have h1 : exp2Neg 1 = 1/2 := by simp [exp2Neg,Real.rpow_neg_one]
    rw [h1] at h
    exact h
  have hE : (pow2Neg r : ℝ) / 2^63 ≤ b := by rw [div_le_iff₀ (by positivity)]; linarith
  have hE' : b * (1 - 1/2^57) ≤ (pow2Neg r : ℝ) / 2^63 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [hsplit]
  unfold idealAccept
  constructor
  · calc
      _ = exp2Neg (2*k*cellTop J + cellTop J^2 + 1/2^48) * (1 - 1/2^57) := by
        rw [exp2Neg_add (2*k*cellTop J + cellTop J^2) (1/2^48)]
      _ ≤ exp2Neg ((x : ℝ) / 2^48) * (1 - 1/2^57) := by gcongr; exact exp2Neg_anti xh.le
      _ = (b * (1 - 1/2^57)) * a := by rw [htwo]; ring
      _ ≤ _ := by rw [mul_comm _ a,mul_comm _ a]; exact mul_le_mul_of_nonneg_left hE' ha.le
  · calc
      _ ≤ b * a := mul_le_mul_of_nonneg_right hE ha.le
      _ = exp2Neg ((x : ℝ) / 2^48) := by rw [htwo]; ring
      _ ≤ _ := exp2Neg_anti xl

theorem accReal_pos (k J : Nat) : 0 < accReal k J := by
  have h := (accReal_bounds k J).1
  refine lt_of_lt_of_le ?_ h
  have := exp2Neg_pos (2*k*cellTop J + cellTop J^2)
  have := exp2Neg_pos (1/2^48)
  unfold idealAccept
  apply mul_pos (mul_pos (by assumption) (by assumption))
  norm_num

theorem accReal_le_one (k J : Nat) : accReal k J ≤ 1 := by
  refine (accReal_bounds k J).2.trans (exp2Neg_le_one ?_)
  have : 0 ≤ cellTop J := by unfold cellTop; positivity
  positivity

/-- `2^-(2^-48) (1 - 2^-57) ≥ 1 - 2^-45`. -/
theorem lower_factor : 1 - 1/2^45 ≤ exp2Neg (1/2^48) * (1 - 1/2^57) := by
  have h := one_sub_le_exp2Neg (show (0:ℝ) ≤ 1/2^48 by positivity)
  nlinarith

/-- Filter soundness (K2-LAW.md section 4): for shell k < 4 and every J
    whose top byte is j, `A/2^16 ≤ G_k(J) ≤ R/2^16`. -/
theorem row_bounds (k J : Nat) (hk : k < 4) (hJ : J < 2^60) :
    (rowAccept k (J / 2^52) : ℝ) / 2^16 ≤ accReal k J ∧
      accReal k J ≤ (rowReject k (J / 2^52) : ℝ) / 2^16 := by
  set j := J / 2^52
  have hj : j < 256 := by
    apply Nat.div_lt_of_lt_mul
    calc J < 2^60 := hJ
      _ = 2^52 * 256 := by norm_num
  have hc := all_range (all_range rows_ok hk) hj
  simp only [rowOk,Bool.and_eq_true,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨ca,cr⟩,-⟩,-⟩ := hc
  have hlo := (exp2Bounds_bounds (2*k*(j+1)*256 + (j+1)^2) 16 (by norm_num)).1
  have hhi := (exp2Bounds_bounds (2*k*j*256 + j^2) 16 (by norm_num)).2
  have hu0 : (j : ℝ) / 256 ≤ cellTop J := by
    have h1 : j * 2^52 ≤ J := Nat.div_mul_le_self J _
    have h1' : (j : ℝ) * 2^52 ≤ J := by exact_mod_cast h1
    unfold cellTop
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hu1 : cellTop J ≤ ((j : ℝ) + 1) / 256 := by
    have h1 : J < (j + 1) * 2^52 := Nat.lt_mul_of_div_lt (Nat.lt_succ_self _) (by positivity)
    have h1' : (J : ℝ) + 1 ≤ ((j : ℝ) + 1) * 2^52 := by
      have : J + 1 ≤ (j + 1) * 2^52 := h1
      exact_mod_cast this
    unfold cellTop
    rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith
  have hS : (rootScale : ℝ) = 2^200 := by norm_num [rootScale]
  have elo : exp2Neg (((2*k*(j+1)*256 + (j+1)^2 : Nat) : ℝ) / 2^16) = idealAccept k (((j : ℝ) + 1) / 256) := by
    unfold idealAccept; congr 1; push_cast; field_simp; ring
  have ehi : exp2Neg (((2*k*j*256 + j^2 : Nat) : ℝ) / 2^16) = idealAccept k ((j : ℝ) / 256) := by
    unfold idealAccept; congr 1; push_cast; field_simp; ring
  rw [elo] at hlo
  rw [ehi] at hhi
  obtain ⟨gl,gh⟩ := accReal_bounds k J
  have hct : 0 ≤ cellTop J := by unfold cellTop; positivity
  constructor
  · have ca' : (rowAccept k j : ℝ) * rootScale^2 ≤
        2^16 * ((exp2Bounds (2*k*(j+1)*256 + (j+1)^2) 16).1 : ℝ) * (rootScale - rootScale/2^45) := by
      have : ((rootScale / 2^45 : Nat) : ℝ) = rootScale / 2^45 := by
        rw [Nat.cast_div (by norm_num [rootScale]) (by positivity)]; push_cast; ring
      have h := ca
      have h' : ((rowAccept k j * rootScale^2 : Nat) : ℝ) ≤
          ((2^16 * (exp2Bounds (2*k*(j+1)*256 + (j+1)^2) 16).1 * (rootScale - rootScale/2^45) : Nat) : ℝ) := by
        exact_mod_cast h
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (by norm_num [rootScale]),this] at h'
      simp only [Nat.cast_pow,Nat.cast_ofNat] at h'
      exact h'
    have hid := idealAccept_anti k hct hu1
    have hlf := lower_factor
    have hpos : 0 ≤ idealAccept k (((j : ℝ) + 1) / 256) := (exp2Neg_pos _).le
    rw [hS] at ca' hlo
    calc
      (rowAccept k j : ℝ) / 2^16 ≤
          ((exp2Bounds (2*k*(j+1)*256 + (j+1)^2) 16).1 : ℝ) / 2^200 * (1 - 1/2^45) := by
        rw [div_le_iff₀ (by positivity)]
        have : (rowAccept k j : ℝ) * (2^200)^2 ≤
            2^16 * ((exp2Bounds (2*k*(j+1)*256 + (j+1)^2) 16).1 : ℝ) * (2^200 - 2^200/2^45) := ca'
        nlinarith
      _ ≤ idealAccept k (((j : ℝ) + 1) / 256) * (1 - 1/2^45) := by gcongr
      _ ≤ idealAccept k (cellTop J) * (exp2Neg (1/2^48) * (1 - 1/2^57)) := by
        apply mul_le_mul hid hlf (by norm_num) (exp2Neg_pos _).le
      _ ≤ accReal k J := by rw [← mul_assoc]; exact gl
  · have cr' : 2^16 * ((exp2Bounds (2*k*j*256 + j^2) 16).2 : ℝ) ≤ (rowReject k j : ℝ) * rootScale := by
      exact_mod_cast cr
    have hid := idealAccept_anti k (by positivity) hu0
    calc
      accReal k J ≤ idealAccept k (cellTop J) := gh
      _ ≤ idealAccept k ((j : ℝ) / 256) := hid
      _ ≤ ((exp2Bounds (2*k*j*256 + j^2) 16).2 : ℝ) / rootScale := hhi
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by rw [hS]; positivity) (by positivity)]
        nlinarith

/-! ### Complete-proposal success and failure (PRIVACY.md 5.4) -/

open scoped ENNReal

theorem acceptance_eq (k J : Nat) : acceptance k J = ENNReal.ofReal (accReal k J) := by
  rw [acceptance,accReal,ENNReal.ofReal_div_of_pos (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_pow (by norm_num)]
  norm_num

theorem shellMass_eq (k : Nat) : shellMass k = ENNReal.ofReal (((2:ℝ)^(k^2+1))⁻¹) := by
  rw [shellMass,ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]
  norm_num

private theorem foldl_sum (f : Nat → Nat) (n : Nat) :
    (List.range n).foldl (fun s j => s + f j) 0 = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,ih,Finset.sum_range_succ]; rfl

private theorem sum_div_blocks (g : Nat → ℝ) (a c : Nat) :
    ∑ J ∈ Finset.range (a*c), g (J / c) = c * ∑ b ∈ Finset.range a, g b := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ,mul_add]
    congr 1
    rw [Finset.sum_congr rfl (g := fun _ => g a)]
    · simp
    · intro x hx
      have hx := Finset.mem_range.mp hx
      congr 1
      rw [Nat.add_comm,Nat.add_mul_div_right _ _ (by omega),Nat.div_eq_of_lt hx,zero_add]

/-- Lower bound for one shell from the certified accept cells. -/
private theorem shell_sum_ge (k : Nat) (hk : k < 4) :
    (acceptTotal k : ℝ) / 2^16 * 2^52 ≤ ∑ J ∈ Finset.range (2^60), accReal k J := by
  have he : (acceptTotal k : ℝ) / 2^16 * 2^52 =
      ∑ J ∈ Finset.range (256*2^52), (rowAccept k (J / 2^52) : ℝ) / 2^16 := by
    rw [sum_div_blocks (fun b => (rowAccept k b : ℝ) / 2^16),acceptTotal,foldl_sum,
      ← Finset.sum_div,Nat.cast_sum,Nat.cast_pow,Nat.cast_ofNat]
    ring
  rw [he,show 256*2^52 = 2^60 by norm_num]
  apply Finset.sum_le_sum
  intro J hJ
  exact (row_bounds k J hk (Finset.mem_range.mp hJ)).1

theorem inv_two_pow_60 : ((2:ℝ≥0∞)^60)⁻¹ = ENNReal.ofReal ((2:ℝ)^60)⁻¹ := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity),ENNReal.ofReal_pow (by norm_num)]
  norm_num

private theorem shell_mass_ge (k : Nat) (hk : k < 3) :
    ENNReal.ofReal (((2:ℝ)^(k^2+1))⁻¹ * ((acceptTotal k : ℝ) / 2^24)) ≤
      ∑ J ∈ Finset.range (2^60), acceptedMass (k,J) := by
  set c : ℝ := ((2:ℝ)^(k^2+1))⁻¹ * ((2:ℝ)^60)⁻¹
  have hc : 0 ≤ c := by positivity
  have hterm (J : Nat) (hJ : J ∈ Finset.range (2^60)) :
      acceptedMass (k,J) = ENNReal.ofReal (c * accReal k J) := by
    have hJ' := Finset.mem_range.mp hJ
    have hK : k ≤ K := by unfold K; omega
    simp only [acceptedMass,hK,hJ',and_self,ite_true]
    rw [shellMass_eq,inv_two_pow_60,acceptance_eq,
      ← ENNReal.ofReal_mul (show (0:ℝ) ≤ ((2:ℝ)^(k^2+1))⁻¹ by positivity),
      ← ENNReal.ofReal_mul hc]
  rw [Finset.sum_congr rfl hterm,← ENNReal.ofReal_sum_of_nonneg
    (fun J _ => mul_nonneg hc (accReal_pos k J).le),← Finset.mul_sum]
  apply ENNReal.ofReal_le_ofReal
  have h := mul_le_mul_of_nonneg_left (shell_sum_ge k (by omega)) hc
  refine le_trans (le_of_eq ?_) h
  simp only [c]
  field_simp

/-- `s ≥ 285096511/2^29` (PRIVACY.md 5.4). -/
theorem success_ge : ENNReal.ofReal ((successNumerator : ℝ) / 2^29) ≤ success := by
  have hsub : ∑ k ∈ Finset.range 3, ∑ J ∈ Finset.range (2^60), acceptedMass (k,J) ≤ success := by
    rw [← Finset.sum_product']
    exact sum_le_tsum _
  refine le_trans ?_ hsub
  refine le_trans ?_ (Finset.sum_le_sum (fun k hk => shell_mass_ge k (Finset.mem_range.mp hk)))
  rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
  apply le_of_eq
  congr 1
  obtain ⟨a0,a1,a2⟩ := accept_totals
  rw [Finset.sum_range_succ,Finset.sum_range_succ,Finset.sum_range_one,a0,a1,a2,
    successNumerator_eq]
  norm_num

/-- Per-coordinate failure: `(1-s)^64 ≤ 10^-21`. -/
theorem attemptsLaw_none_le : attemptsLaw none ≤ ENNReal.ofReal ((10:ℝ)^21)⁻¹ := by
  rw [attemptsLaw_none]
  have hf := failure_rational
  have hs0 := success_ge
  rw [successNumerator_eq] at hf hs0
  have hs : 1 - success ≤ ENNReal.ofReal (((2^29 - 285096511 : Nat) : ℝ) / 2^29) := by
    have h1 : ENNReal.ofReal (((2^29 - 285096511 : Nat) : ℝ) / 2^29) =
        1 - ENNReal.ofReal ((285096511 : ℝ) / 2^29) := by
      rw [← ENNReal.ofReal_one,← ENNReal.ofReal_sub _ (by positivity)]
      congr 1
      norm_num
    rw [h1]
    exact tsub_le_tsub_left (by exact_mod_cast hs0) 1
  calc
    _ ≤ (ENNReal.ofReal (((2^29 - 285096511 : Nat) : ℝ) / 2^29))^M := pow_le_pow_left' hs M
    _ = ENNReal.ofReal ((((2^29 - 285096511 : Nat) : ℝ) / 2^29)^M) :=
      (ENNReal.ofReal_pow (by positivity) M).symm
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have h' : (10:ℝ)^21 * ((2^29 - 285096511 : Nat) : ℝ)^M ≤ ((2:ℝ)^29)^M := by
        exact_mod_cast hf
      rw [div_pow,div_le_iff₀ (by positivity),inv_mul_eq_div,le_div_iff₀ (by positivity)]
      linarith

end OpenDPKernels
