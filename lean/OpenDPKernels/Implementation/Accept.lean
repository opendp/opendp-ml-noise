module

public import OpenDPKernels.Spec.Bounds
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Positivity

@[expose] public section

/-! The native acceptance decision (`k2_accept_core`, K2-LAW.md section 4).

`nativeDecision k J V` follows the native procedure on the uniform integers
`J < 2^60` and `V < 2^(n+63)` that its bit stream determines: for `k < 4` the
byte filter on the top 8 and then 16 bits of `V` (with the row of the top byte
of `J`), then the exact comparison of the remaining bits of `V` against `E`
in 8-bit chunks, most significant first. `nativeDecision_eq` proves it decides
exactly `V < E` for every `J` and `V`, so early filter decisions never change
the law (the eager comparison is the reference). -/

namespace OpenDPKernels

open OpenDP

/-- Bits `[p, p+w)`, most significant first, of an `L`-bit number. -/
def chunkAt (L x p w : Nat) : Nat := x / 2^(L - p - w) % 2^w

/-- `k2_compare_v` once the first `p` bits of `V` and `E` agree. -/
def compareFrom (L V E p : Nat) : Bool :=
  if p < L then
    let w := min 8 (L - p)
    if chunkAt L V p w < chunkAt L E p w then true
    else if chunkAt L E p w < chunkAt L V p w then false
    else compareFrom L V E (p + w)
  else false
termination_by L - p

/-- The byte filter of `k2_accept_core` for a table shell with row `(A, R - 1)`,
    falling back to the exact comparison after 16 bits. -/
def filterDecision (L V E A R1 : Nat) : Bool :=
  let vhi := V / 2^(L - 8)
  if vhi < A / 2^8 then true
  else if R1 / 2^8 < vhi then false
  else
    let v16 := V / 2^(L - 16)
    if v16 < A then true
    else if R1 < v16 then false
    else if v16 < E / 2^(L - 16) then true
    else if E / 2^(L - 16) < v16 then false
    else compareFrom L V E 16

/-- The decision of `k2_accept_core` for shell `k`, cell `J` and comparison integer `V`. -/
def nativeDecision (k J V : Nat) : Bool :=
  if k < 4 then
    filterDecision ((threshold k J).1 + 63) V (threshold k J).2
      (rowAccept k (J / 2^52)) (rowReject k (J / 2^52) - 1)
  else compareFrom ((threshold k J).1 + 63) V (threshold k J).2 0

theorem div_pow_split (x s w : Nat) : x / 2^s = 2^w * (x / 2^(s + w)) + x / 2^s % 2^w := by
  rw [pow_add,← Nat.div_div_eq_div_mul,Nat.div_add_mod]

theorem compareFrom_spec (L V E p : Nat) (hp : p ≤ L) (h : V / 2^(L - p) = E / 2^(L - p)) :
    compareFrom L V E p = decide (V < E) := by
  induction h' : L - p using Nat.strong_induction_on generalizing p with
  | _ m ih =>
    unfold compareFrom
    by_cases hpl : p < L
    · simp only [hpl,ite_true]
      unfold chunkAt
      set w := min 8 (L - p)
      set s := L - p - w
      have hs : L - p = s + w := by omega
      have hV := div_pow_split V s w
      have hE := div_pow_split E s w
      rw [← hs,h] at hV
      rw [← hs] at hE
      split_ifs with h1 h2
      · have : V / 2^s < E / 2^s := by omega
        exact (decide_eq_true (Nat.lt_of_div_lt_div this)).symm
      · have : E / 2^s < V / 2^s := by omega
        exact (decide_eq_false (not_lt.2 (Nat.lt_of_div_lt_div this).le)).symm
      · have heq : V / 2^s = E / 2^s := by omega
        exact ih s (by omega) (p + w) (by omega) (by rw [show L - (p + w) = s by omega]; exact heq)
          (by omega)
    · have hpL : p = L := by omega
      subst hpL
      simp only [Nat.sub_self,pow_zero,Nat.div_one] at h
      subst h
      simp

/-- `E < 2^(n+63)`: the threshold fits the comparison width (K2-LAW.md section 1). -/
theorem threshold_lt (k J : Nat) : (threshold k J).2 < 2^((threshold k J).1 + 63) := by
  have hx : 1 ≤ exponent k J := by
    unfold exponent
    have : 1 ≤ (J+1)*(J+1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    apply (Nat.le_div_iff_mul_le (by positivity)).2
    omega
  have hr : exponent k J % 2^48 < 2^48 := Nat.mod_lt _ (by positivity)
  have hb := (pow2Neg_bounds _ hr).1
  have h63 : (pow2Neg (exponent k J % 2^48) : ℝ) ≤ 2^63 := by
    refine hb.trans (mul_le_of_le_one_right (by norm_num) ?_)
    rw [← exp2Neg_zero]
    exact exp2Neg_anti (by positivity)
  simp only [threshold]
  by_cases hn : 1 ≤ exponent k J / 2^48
  · have : (pow2Neg (exponent k J % 2^48)) ≤ 2^63 := by exact_mod_cast h63
    calc pow2Neg (exponent k J % 2^48) ≤ 2^63 := this
      _ < 2^(exponent k J / 2^48 + 63) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  · have hn0 : exponent k J / 2^48 = 0 := by omega
    rw [hn0]
    have hr0 : 0 < exponent k J % 2^48 := by
      have := Nat.div_add_mod (exponent k J) (2^48)
      rw [hn0] at this
      omega
    have : (pow2Neg (exponent k J % 2^48) : ℝ) < 2^63 := by
      refine lt_of_le_of_lt hb (mul_lt_of_lt_one_right (by norm_num) ?_)
      unfold exp2Neg
      apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
      have : (0:ℝ) < ((exponent k J % 2^48 : Nat) : ℝ) := by exact_mod_cast hr0
      have : (0:ℝ) < ((exponent k J % 2^48 : Nat) : ℝ) / 2^48 := by positivity
      linarith
    exact_mod_cast this

theorem filterDecision_spec (L V E A Rr m : Nat) (hL : L = m + 16) (hR1 : 1 ≤ Rr)
    (hAE : A * 2^m ≤ E) (hER : E ≤ Rr * 2^m) :
    filterDecision L V E A (Rr - 1) = decide (V < E) := by
  have hP0 : 0 < 2^m := by positivity
  generalize hP : 2^m = P at hAE hER hP0
  have h8 : 2^(L - 8) = P * 2^8 := by rw [show L - 8 = m + 8 by omega,pow_add,hP]
  have h16 : 2^(L - 16) = P := by rw [show L - 16 = m by omega,hP]
  unfold filterDecision
  simp only
  rw [h8,h16]
  split_ifs with h1 h2 h3 h4 h5 h6
  · have hq := Nat.lt_mul_div_succ V (show 0 < P * 2^8 by positivity)
    have hA8 : (V / (P * 2^8) + 1) * 2^8 ≤ A := by
      have := Nat.div_mul_le_self A (2^8)
      have : V / (P * 2^8) + 1 ≤ A / 2^8 := h1
      nlinarith
    symm
    apply decide_eq_true
    calc V < P * 2^8 * (V / (P * 2^8) + 1) := hq
      _ = (V / (P * 2^8) + 1) * 2^8 * P := by ring
      _ ≤ A * P := Nat.mul_le_mul_right _ hA8
      _ ≤ E := hAE
  · have hv := Nat.div_mul_le_self V (P * 2^8)
    have hr8 : Rr ≤ V / (P * 2^8) * 2^8 := by
      have := Nat.lt_mul_div_succ (Rr - 1) (show 0 < 2^8 by positivity)
      have : (Rr - 1) / 2^8 + 1 ≤ V / (P * 2^8) := h2
      have : 2^8 * ((Rr - 1) / 2^8 + 1) ≤ 2^8 * (V / (P * 2^8)) := Nat.mul_le_mul_left _ this
      omega
    symm
    apply decide_eq_false
    apply not_lt.2
    calc E ≤ Rr * P := hER
      _ ≤ V / (P * 2^8) * 2^8 * P := Nat.mul_le_mul_right _ hr8
      _ = V / (P * 2^8) * (P * 2^8) := by ring
      _ ≤ V := hv
  · have hq := Nat.lt_mul_div_succ V hP0
    symm
    apply decide_eq_true
    calc V < P * (V / P + 1) := hq
      _ ≤ P * A := Nat.mul_le_mul_left _ h3
      _ = A * P := by ring
      _ ≤ E := hAE
  · have hv := Nat.div_mul_le_self V P
    symm
    apply decide_eq_false
    apply not_lt.2
    calc E ≤ Rr * P := hER
      _ ≤ V / P * P := Nat.mul_le_mul_right _ (by omega)
      _ ≤ V := hv
  · symm
    exact decide_eq_true (Nat.lt_of_div_lt_div h5)
  · symm
    exact decide_eq_false (not_lt.2 (Nat.lt_of_div_lt_div h6).le)
  · exact compareFrom_spec L V E 16 (by omega) (by rw [h16]; omega)

/-- **Lazy acceptance is exact.** For every cell `J < 2^60` and comparison
    integer `V < 2^(n+63)`, the native decision (byte filter for `k < 4`,
    then chunked comparison) is `V < E`. -/
theorem nativeDecision_eq (k J V : Nat) (hJ : J < 2^60)
    (hV : V < 2^((threshold k J).1 + 63)) :
    nativeDecision k J V = decide (V < (threshold k J).2) := by
  have hE := threshold_lt k J
  unfold nativeDecision
  by_cases hk : k < 4
  · simp only [hk,ite_true]
    obtain ⟨hA,hR⟩ := row_bounds k J hk hJ
    have hR1 : 1 ≤ rowReject k (J / 2^52) := by simp [rowReject]
    unfold accReal at hA hR
    generalize rowAccept k (J / 2^52) = A at hA ⊢
    generalize rowReject k (J / 2^52) = Rr at hR hR1 ⊢
    generalize (threshold k J).2 = E at hA hR hE ⊢
    generalize (threshold k J).1 = n at hA hR hE hV ⊢
    have h2 : (2:ℝ)^(n + 63) = 2^16 * 2^(n + 47) := by rw [← pow_add]; congr 1; omega
    rw [h2] at hA hR
    apply filterDecision_spec (n + 63) V E A Rr (n + 47) (by omega) hR1
    · have : (A:ℝ) * 2^(n+47) ≤ E := by
        have := mul_le_mul_of_nonneg_right hA (by positivity : (0:ℝ) ≤ 2^16 * 2^(n+47))
        field_simp at this
        linarith
      exact_mod_cast this
    · have : (E:ℝ) ≤ Rr * 2^(n+47) := by
        have := mul_le_mul_of_nonneg_right hR (by positivity : (0:ℝ) ≤ 2^16 * 2^(n+47))
        field_simp at this
        linarith
      exact_mod_cast this
  · simp only [hk,ite_false]
    exact compareFrom_spec _ V _ 0 (by omega)
      (by rw [Nat.sub_zero,Nat.div_eq_of_lt hV,Nat.div_eq_of_lt hE])

end OpenDPKernels
