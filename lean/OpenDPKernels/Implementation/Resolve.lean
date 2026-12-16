module

public import OpenDPKernels.Spec.Release

@[expose] public section

/-! Lazy finalizer of the native sampler (PRIVACY.md Lemma 6.2), as integer
functions of the drawn quantities.

`resolveIndex` mirrors `normalized_resolve`: from the shell `k`, the first `d`
bits `P` of `J` and the sign, it brackets the grid position `N` of every
completion of `J` in `[lo, hi)` and returns the output index when both ends give
the same one. `resolveIndex_spec` proves that index is the full-depth
`outIndex R t N` of *every* completion: unread bits of `J` cannot change the
release. `lazyIndex` mirrors the loop of `finalize_normalized` (refine to the
start depth, then nibble by nibble until resolved); it always returns the
full-depth index (`lazyIndex_spec`), whatever its starting depth.

Arithmetic is on unbounded integers here; the `int64_t` mirror and its ranges
are `normalizedResolve_eq` and `normalizedResolve_in_range` in `OpenDPKernels.Implementation.FixedWidth`. -/

namespace OpenDPKernels

open OpenDP

/-! ### Round-half-even facts -/

theorem rnEven_mono (x y : ℤ) (s : Nat) (h : x ≤ y) : rnEven x s ≤ rnEven y s := by
  have hm : (0 : ℤ) < 2^s := by positivity
  have hq := Int.ediv_le_ediv hm h
  have hx := Int.mul_ediv_add_emod x (2^s)
  have hy := Int.mul_ediv_add_emod y (2^s)
  have hx0 := Int.emod_nonneg x hm.ne'
  have hx1 := Int.emod_lt_of_pos x hm
  have hy0 := Int.emod_nonneg y hm.ne'
  have hy1 := Int.emod_lt_of_pos y hm
  unfold rnEven
  generalize (2:ℤ)^s = m at *
  generalize x / m = qx at *
  generalize y / m = qy at *
  generalize x % m = rx at *
  generalize y % m = ry at *
  rcases hq.lt_or_eq with hq | rfl
  · simp only
    split_ifs <;> omega
  · simp only
    split_ifs <;> omega

theorem rnEven_neg (x : ℤ) (s : Nat) : rnEven (-x) s = -rnEven x s := by
  have hm : (0 : ℤ) < 2^s := by positivity
  have hx := Int.mul_ediv_add_emod x (2^s)
  have hx0 := Int.emod_nonneg x hm.ne'
  have hx1 := Int.emod_lt_of_pos x hm
  unfold rnEven
  generalize (2:ℤ)^s = m at *
  generalize hq : x / m = q at *
  generalize hr : x % m = r at *
  by_cases hr0 : r = 0
  · obtain ⟨h1,h2⟩ := (Int.ediv_emod_unique (a := -x) (r := 0) (q := -q) hm).2
      ⟨by linear_combination -hx + hr0, le_rfl, hm⟩
    rw [h1,h2]
    simp only
    split_ifs <;> omega
  · obtain ⟨h1,h2⟩ := (Int.ediv_emod_unique (a := -x) (r := m - r) (q := -q-1) hm).2
      ⟨by linear_combination -hx, by omega, by omega⟩
    rw [h1,h2]
    simp only
    split_ifs <;> omega

theorem rnEven_double (x : ℤ) (s : Nat) : rnEven (2*x) (s+1) = rnEven x s := by
  have hm : (0 : ℤ) < 2^s := by positivity
  unfold rnEven
  rw [pow_succ, mul_comm _ (2:ℤ), Int.mul_ediv_mul_of_pos _ _ (by norm_num),
    Int.mul_emod_mul_of_pos _ _ (by norm_num)]
  have hx0 := Int.emod_nonneg x hm.ne'
  generalize (2:ℤ)^s = m at *
  simp only
  split_ifs <;> omega

/-- An odd numerator is never a tie: `RN_even((2x+1)/2^(t+1)) = ⌊(x + 2^(t-1))/2^t⌋`. -/
theorem rnEven_odd (x : ℤ) (t : Nat) (ht : 1 ≤ t) :
    rnEven (2*x+1) (t+1) = (x + 2^(t-1)) / 2^t := by
  obtain ⟨u,rfl⟩ : ∃ u, t = u + 1 := ⟨t-1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hh : (0 : ℤ) < 2^u := by positivity
  have h4 : (2:ℤ)^(u+1+1) = 4 * 2^u := by ring
  have h2 : (2:ℤ)^(u+1) = 2 * 2^u := by ring
  unfold rnEven
  rw [h4,h2]
  have hd := Int.mul_ediv_add_emod (2*x+1) (4 * 2^u)
  have hr0 := Int.emod_nonneg (2*x+1) (by positivity : (4 * 2^u : ℤ) ≠ 0)
  have hr1 := Int.emod_lt_of_pos (2*x+1) (by positivity : (0:ℤ) < 4 * 2^u)
  generalize (2:ℤ)^u = h at *
  generalize (2*x+1) / (4*h) = q at *
  generalize (2*x+1) % (4*h) = r at *
  have hP : 4 * h * q = 4 * (h * q) := by ring
  rw [hP] at hd
  have hdiv (q' : ℤ) (hl : 0 ≤ x + h - 2 * (h * q')) (hu : x + h - 2 * (h * q') < 2 * h) :
      (x + h) / (2 * h) = q' := by
    have he : x + h = (x + h - 2 * (h * q')) + 2 * h * q' := by ring
    rw [he, Int.add_mul_ediv_left _ _ (by omega), Int.ediv_eq_zero_of_lt hl hu, zero_add]
  have hP1 : h * (q + 1) = h * q + h := by ring
  simp only
  split_ifs with c1 c2
  · exact (hdiv q (by omega) (by omega)).symm
  · rw [hdiv (q+1) (by rw [hP1]; omega) (by rw [hP1]; omega)]
  all_goals omega

/-- `outIndex` in closed form: the clip values below `-R` and from `R`, and
    `⌊(N + 2^(t-1)) / 2^t⌋` between. -/
theorem outIndex_eq (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (x : ℤ) :
    outIndex R t x = if x < -R then -rnEven R t else if R ≤ x then rnEven R t
      else (x + 2^(t-1)) / 2^t := by
  unfold outIndex
  split_ifs with h1 h2
  · rw [show max (-2*R) (min (2*x+1) (2*R)) = -(2*R) by omega, rnEven_neg, rnEven_double]
  · rw [show max (-2*R) (min (2*x+1) (2*R)) = 2*R by omega, rnEven_double]
  · rw [show max (-2*R) (min (2*x+1) (2*R)) = 2*x+1 by omega, rnEven_odd x t ht]

theorem outIndex_mono (R : ℤ) (t : Nat) (x y : ℤ) (h : x ≤ y) : outIndex R t x ≤ outIndex R t y :=
  rnEven_mono _ _ _ (by omega)

/-! ### `normalized_resolve` and Lemma 6.2 -/

/-- Native `i_lo`: the index just above the open endpoint `lo`. -/
def clipLo (R : ℤ) (t : Nat) (lo : ℤ) : ℤ :=
  if lo < -R then -rnEven R t else if R ≤ lo then rnEven R t else (lo + 2^(t-1)) / 2^t

/-- Native `i_hi`: the index just below the open endpoint `hi`. -/
def clipHi (R : ℤ) (t : Nat) (hi : ℤ) : ℤ :=
  if R < hi then rnEven R t else if hi ≤ -R then -rnEven R t else (hi + 2^(t-1) - 1) / 2^t

/-- The range `[lo, hi)` of grid positions of the completions of the depth-`d`
    prefix `P` (deeper than `q` bits only the first `q` matter). -/
def resolveRange (C : ℤ) (k P d : Nat) (neg : Bool) : ℤ × ℤ :=
  let P' := P / 2^(d - gridBits)
  let s := gridBits - d
  let near : ℤ := 2^gridBits * k + P' * 2^s
  let far : ℤ := near + 2^s
  if neg then (C - far, C - near) else (C + near, C + far)

/-- `normalized_resolve`: the index if the prefix determines it. -/
def resolveIndex (R : ℤ) (t : Nat) (C : ℤ) (k P d : Nat) (neg : Bool) : Option ℤ :=
  let r := resolveRange C k P d neg
  if clipLo R t r.1 = clipHi R t r.2 then some (clipLo R t r.1) else none

theorem clipLo_eq (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (lo : ℤ) :
    clipLo R t lo = outIndex R t lo := by
  rw [outIndex_eq R t hR ht]; rfl

theorem clipHi_eq (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (hi : ℤ) :
    clipHi R t hi = outIndex R t (hi - 1) := by
  rw [outIndex_eq R t hR ht, clipHi]
  split_ifs <;> first | omega | (congr 1; ring)

/-- Every completion `J` of the prefix lies in the range. -/
theorem resolveRange_mem (C : ℤ) (k J d : Nat) (hd : d ≤ 60) (neg : Bool) :
    let r := resolveRange C k (J / 2^(60-d)) d neg
    r.1 ≤ gridIndex C ((k,J),!neg) ∧ gridIndex C ((k,J),!neg) < r.2 := by
  have hP : J / 2^(60-d) / 2^(d - gridBits) = J / 2^(60 - gridBits) / 2^(gridBits - d) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add]
    congr 2
    unfold gridBits
    omega
  have hu := Nat.div_add_mod (J / 2^(60 - gridBits)) (2^(gridBits - d))
  have hm := Nat.mod_lt (J / 2^(60 - gridBits)) (show 0 < 2^(gridBits - d) by positivity)
  unfold resolveRange gridIndex
  simp only
  rw [hP, show (2:ℤ)^(gridBits - d) = ((2^(gridBits - d) : ℕ) : ℤ) by push_cast; ring]
  generalize J / 2^(60 - gridBits) = u at *
  generalize 2^(gridBits - d) = m at *
  generalize u / m = v at *
  generalize u % m = w at *
  have hc : (u : ℤ) = m * v + w := by exact_mod_cast hu.symm
  have hmc : (w : ℤ) < m := by exact_mod_cast hm
  cases neg <;> simp only [Bool.not_false, Bool.not_true, ite_true, Bool.false_eq_true, ite_false] <;>
    constructor <;> nlinarith [hc, hmc]

/-- **Lemma 6.2.** A resolved prefix gives the full-depth index of every completion. -/
theorem resolveIndex_spec (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (C : ℤ) (k J d : Nat)
    (hd : d ≤ 60) (neg : Bool) (i : ℤ) (h : resolveIndex R t C k (J / 2^(60-d)) d neg = some i) :
    outIndex R t (gridIndex C ((k,J),!neg)) = i := by
  obtain ⟨h1,h2⟩ := resolveRange_mem C k J d hd neg
  unfold resolveIndex at h
  simp only at h
  split_ifs at h with he
  cases h
  rw [clipLo_eq R t hR ht] at he ⊢
  rw [clipHi_eq R t hR ht] at he
  apply le_antisymm
  · rw [he]; exact outIndex_mono _ _ _ _ (by omega)
  · exact outIndex_mono _ _ _ _ h1

/-- From depth `q = 42` on, the range is a single position and always resolves. -/
theorem resolveIndex_deep (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (C : ℤ) (k P d : Nat)
    (hd : gridBits ≤ d) (neg : Bool) : (resolveIndex R t C k P d neg).isSome := by
  unfold resolveIndex
  simp only
  rw [clipLo_eq R t hR ht, clipHi_eq R t hR ht]
  have hs : gridBits - d = 0 := by omega
  unfold resolveRange
  simp only [hs, pow_zero, mul_one]
  cases neg <;> simp <;> congr 1 <;> ring

/-! ### The finalizer loop -/

/-- `normalized_start_depth`: `p + 2` rounded up to a nibble, plus four guard bits,
    capped at `NORMALIZED_MAX_DEPTH = 44`; `p = 42 - t`. -/
def startDepth (t : Nat) : Nat := min ((gridBits - t + 2 + 3) / 4 * 4 + 4) 44

/-- The loop of `finalize_normalized` from an accepted prefix of depth `d` (8 or
    60): refine `J` a nibble at a time to the start depth, then until resolved.
    Returns the index and the depth at which it resolved. -/
def lazyIndex (R : ℤ) (t : Nat) (C : ℤ) (k J : Nat) (neg : Bool) (d : Nat) : ℤ × Nat :=
  if d < startDepth t then lazyIndex R t C k J neg (d + 4)
  else match resolveIndex R t C k (J / 2^(60-d)) d neg with
    | some i => (i, d)
    | none => if d < 60 then lazyIndex R t C k J neg (d + 4) else (0, d)
termination_by 60 - d
decreasing_by
  · have : startDepth t ≤ 44 := min_le_right _ _
    omega
  · omega

/-- The finalizer returns the full-depth index, from any starting depth. -/
theorem lazyIndex_spec (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (C : ℤ) (k J : Nat)
    (neg : Bool) (d : Nat) (hd : d ≤ 60) :
    (lazyIndex R t C k J neg d).1 = outIndex R t (gridIndex C ((k,J),!neg)) := by
  induction d using lazyIndex.induct R t C k J neg with
  | case1 d hs ih =>
    have : startDepth t ≤ 44 := min_le_right _ _
    rw [lazyIndex]
    simp only [hs, ↓reduceIte]
    exact ih (by omega)
  | case2 d hs i hr =>
    rw [lazyIndex]
    simp only [hs, hr, ↓reduceIte]
    exact (resolveIndex_spec R t hR ht C k J d hd neg i hr).symm
  | case3 d hs hr hl ih =>
    have hdeep : d < gridBits := by
      by_contra hc
      have := resolveIndex_deep R t hR ht C k (J / 2^(60-d)) d (by omega) neg
      rw [hr] at this
      exact absurd this (by simp)
    rw [lazyIndex]
    simp only [hs, hr, hl, ↓reduceIte]
    exact ih (by unfold gridBits at hdeep; omega)
  | case4 d hs hr hl =>
    exfalso
    have := resolveIndex_deep R t hR ht C k (J / 2^(60-d)) d (by unfold gridBits; omega) neg
    rw [hr] at this
    exact absurd this (by simp)

end OpenDPKernels
