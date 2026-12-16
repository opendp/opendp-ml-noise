module

public import OpenDPKernels.Spec.Bounds
public import Mathlib.Algebra.Group.Int.Defs

@[expose] public section

/-! The finite release (PRIVACY.md 1.3): what the mechanism outputs, as laws.

One coordinate at aligned center `C` releases `ψ N` for the grid index `N` of an
accepted proposal with a fair sign (`release`), or FAIL. Coordinates are
independent and the vector is released only if all succeed (`vectorRelease`).
The native output index is `outIndex` and its binary32 encoding `encodeF32`.
These definitions are the common target of the privacy proofs (`OpenDPKernels.Privacy.Coupling`,
`OpenDPKernels.Privacy.Vector`) and of the implementation refinements (`OpenDPKernels.Implementation.Reference` onward). -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

/-! ### One coordinate -/

/-- Signed grid offset of a successful proposal: `N = C + D` for a nonnegative
    sign, `C - D - 1` otherwise, with `D = 2^q k + ⌊J / 2^(60-q)⌋`. -/
def gridIndex (C : ℤ) (x : (Nat × Nat) × Bool) : ℤ :=
  let D : ℤ := 2^gridBits * x.1.1 + ((x.1.2 / 2^(60 - gridBits) : Nat) : ℤ)
  if x.2 then C + D else C - D - 1

/-- An accepted proposal with an independent fair sign; `none` is FAIL. -/
noncomputable def signedLaw : Law (Option ((Nat × Nat) × Bool))
  | none => attemptsLaw none
  | some x => attemptsLaw (some x.1) * 2⁻¹

/-- One coordinate at aligned center `C`: the output `ψ N` of its grid index, or FAIL. -/
noncomputable def release (ψ : ℤ → Out) (C : ℤ) : Law (Option Out) :=
  Law.push signedLaw (Option.map fun x => ψ (gridIndex C x))

/-! ### Total masses -/

theorem acceptance_le_one (k J : Nat) : acceptance k J ≤ 1 := by
  rw [acceptance_eq,← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (accReal_le_one k J)

theorem shellMass_le (k : Nat) : shellMass k ≤ 2⁻¹ ^ (k + 1) := by
  rw [shellMass,ENNReal.inv_pow]
  apply pow_le_pow_of_le_one bot_le (ENNReal.inv_le_one.mpr one_le_two)
  have := Nat.le_self_pow (n := 2) (by norm_num) k
  omega

theorem success_le_one : success ≤ 1 := by
  have h1 (kJ : Nat × Nat) : acceptedMass kJ ≤ if kJ.2 < 2^60 then shellMass kJ.1 * (2^60)⁻¹ else 0 := by
    unfold acceptedMass
    split_ifs with h h'
    · calc _ ≤ shellMass kJ.1 * (2^60)⁻¹ * 1 := by gcongr; exact acceptance_le_one _ _
        _ = _ := mul_one _
    · exact absurd h.2 h'
    · exact bot_le
    · exact bot_le
  have h2 (k : Nat) : (∑' J : Nat, if J < 2^60 then shellMass k * (2^60)⁻¹ else 0) = shellMass k := by
    rw [tsum_eq_sum (s := Finset.range (2^60)) (fun J hJ => by simp_all)]
    rw [Finset.sum_congr rfl (g := fun _ => shellMass k * (2^60)⁻¹) (fun J hJ => by simp_all),
      Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    rw [Nat.cast_pow,Nat.cast_ofNat,mul_comm,mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),mul_one]
  calc success = ∑' kJ, acceptedMass kJ := rfl
    _ ≤ ∑' kJ : Nat × Nat, if kJ.2 < 2^60 then shellMass kJ.1 * (2^60)⁻¹ else 0 := tsum_le_tsum h1
    _ = ∑' k, shellMass k := by rw [tsum_prod']; exact tsum_congr h2
    _ ≤ ∑' k : Nat, (2:ℝ≥0∞)⁻¹ ^ (k + 1) := tsum_le_tsum shellMass_le
    _ = 1 := by
      rw [ENNReal.tsum_geometric_add_one,ENNReal.one_sub_inv_two,inv_inv,ENNReal.inv_mul_cancel (by simp) (by simp)]

theorem firstSuccess_total (p : Law (Option X)) (hp : p none + ∑' x, p (some x) = 1) (n : Nat) :
    firstSuccess p n none + ∑' x, firstSuccess p n (some x) = 1 := by
  induction n with
  | zero => simp [firstSuccess]
  | succ n ih =>
    simp only [firstSuccess]
    rw [tsum_add,ENNReal.tsum_mul_left]
    calc p none * firstSuccess p n none + ((∑' x, p (some x)) + p none * ∑' x, firstSuccess p n (some x))
        = p none * (firstSuccess p n none + ∑' x, firstSuccess p n (some x)) + ∑' x, p (some x) := by
          ring
      _ = 1 := by rw [ih,mul_one,hp]

theorem attemptsLaw_total : attemptsLaw none + ∑' kJ, attemptsLaw (some kJ) = 1 :=
  firstSuccess_total proposal (tsub_add_cancel_of_le success_le_one) M

theorem signedLaw_probability : signedLaw.IsProbability := by
  unfold Law.IsProbability
  have hsplit := (Equiv.optionEquivSumPUnit.{0} ((Nat × Nat) × Bool)).symm.tsum_eq signedLaw
  rw [← hsplit,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable]
  simp only [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr,signedLaw,
    tsum_fintype,Finset.univ_unique,Finset.sum_singleton]
  rw [tsum_prod',← attemptsLaw_total,add_comm]
  congr 1
  apply tsum_congr
  intro kJ
  rw [tsum_fintype,Fintype.sum_bool,← mul_add,ENNReal.inv_two_add_inv_two,mul_one]

/-! ### Vectors -/

/-- Independent coordinates. -/
noncomputable def piLaw (P : Fin d → Law A) : Law (Fin d → A) := fun v => ∏ i, P i (v i)

theorem piLaw_probability [Fintype A] [DecidableEq A] (P : Fin d → Law A)
    (hP : ∀ i, (P i).IsProbability) : (piLaw P).IsProbability := by
  unfold Law.IsProbability piLaw
  rw [tsum_fintype,← Fintype.prod_sum]
  apply Finset.prod_eq_one
  intro i _
  have := hP i
  rwa [Law.IsProbability,tsum_fintype] at this

/-- All coordinates succeed, or a single FAIL. -/
def allSome (v : Fin d → Option B) : Option (Fin d → B) :=
  if h : ∀ i, (v i).isSome then some fun i => (v i).get (h i) else none

/-- The vector release at aligned centers `C`. -/
noncomputable def vectorRelease (ψ : ℤ → Fin n) (C : Fin d → ℤ) : Law (Option (Fin d → Fin n)) :=
  (piLaw fun i => release ψ (C i)).push allSome

theorem release_probability (ψ : ℤ → Fin n) (C : ℤ) : (release ψ C).IsProbability :=
  Law.push_probability _ signedLaw_probability _

theorem vectorRelease_probability (ψ : ℤ → Fin n) (C : Fin d → ℤ) :
    (vectorRelease ψ C).IsProbability :=
  Law.push_probability _ (piLaw_probability _ fun i => release_probability ψ (C i)) _

/-! ### The normalized-lattice output index (PRIVACY.md 1.3) -/

/-- Exact round-half-even of `x / 2^s`. -/
def rnEven (x : ℤ) (s : Nat) : ℤ :=
  let q := x / 2^s
  let r := x % 2^s
  if 2 * r < 2^s then q else if 2^s < 2 * r then q + 1 else if q % 2 = 0 then q else q + 1

/-- `I = RN_even(clamp(2N+1, -2R, 2R) / 2^(t+1))`. -/
def outIndex (R : ℤ) (t : Nat) (N : ℤ) : ℤ := rnEven (max (-2*R) (min (2*N+1) (2*R))) (t+1)

theorem outIndex_hi (R : ℤ) (t : Nat) (hR : 0 ≤ R) (N : ℤ) (hN : R ≤ N) :
    outIndex R t N = outIndex R t R := by
  unfold outIndex
  congr 1
  omega

theorem outIndex_lo (R : ℤ) (t : Nat) (hR : 0 ≤ R) (N : ℤ) (hN : N ≤ -R-1) :
    outIndex R t N = outIndex R t (-R-1) := by
  unfold outIndex
  congr 1
  omega

/-! ### Binary32 encoding (`normalized_index_to_f32`) -/

/-- `RN_even` of `mag > 0` to 24 significant bits, as `(q, e)` with
    `2^23 ≤ q < 2^24` and value `q 2^(e-23)`. -/
def round24 (mag : Nat) : Nat × Int :=
  let b := Nat.log2 mag + 1
  if b ≤ 24 then (mag * 2^(24 - b), (b : Int) - 1)
  else
    let sh := b - 24
    let q0 := mag / 2^sh
    let r := mag % 2^sh
    let half := 2^(sh - 1)
    let q1 := if half < r ∨ (r = half ∧ q0 % 2 = 1) then q0 + 1 else q0
    if q1 = 2^24 then (2^23, (b : Int)) else (q1, (b : Int) - 1)

/-- The binary32 bits of the release of index `I` with scale mantissa `ma` and
    output exponent `s = e_a - p`; `none` when the value is not a normal
    binary32 (the native routine fails in that case). -/
def encodeF32 (ma : Nat) (s : Int) (I : Int) : Option UInt32 :=
  if I = 0 then some 0 else
  let (q, e) := round24 (ma * I.natAbs)
  let biased := e + s + 127
  if biased < 1 ∨ 254 < biased then none
  else some (UInt32.ofNat ((if I < 0 then 2^31 else 0) + biased.toNat * 2^23 + (q - 2^23)))

/-- The public scale `a = m_a 2^e_a`. -/
def scaleOf (ma : Nat) (ea : Int) : ℚ := (ma : ℚ) * (2 : ℚ) ^ ea

/-- The output exponent `e_a - p`, `p = 42 - t`. -/
def outExponent (ea : Int) (t : Nat) : Int := ea - ((gridBits : Int) - t)

end OpenDPKernels
