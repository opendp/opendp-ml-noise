module

public import OpenDP.Samplers
public import OpenDPKernels.Spec.Tables
public import Mathlib.Algebra.Group.Nat.Defs
public meta import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public meta import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

/-! The authoritative finite K2 law (K2-LAW.md section 1, PRIVACY.md 1.3).

The threshold uses natural-number arithmetic only. Probability masses are
extended nonnegative reals; no sample space is enumerated. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

/-- Shell bound `NATIVE_SAMPLER_K_MAX`. -/
def K : Nat := 185362
/-- Complete-proposal cap `MAX_ATTEMPTS`. -/
def M : Nat := 64
/-- Center-grid precision `NORMALIZED_GRID_BITS`. -/
def gridBits : Nat := 42

/-- The certified factor `C[t,d]`, for 1 ≤ t ≤ 12 and 1 ≤ d ≤ 15. -/
def chunk (t d : Nat) : Nat := (pow2Chunk.getD (t-1) []).getD d 0

/-- Hexadecimal digit t (most significant first) of the 48-bit fraction. -/
def digit (r t : Nat) : Nat := r / 2^(48-4*t) % 16

def pow2NegStep (r acc t : Nat) : Nat :=
  if digit r t = 0 then acc else acc * chunk t (digit r t) / 2^64

/-- The accumulator after digits 1, ..., t (`k2_pow2_neg`). -/
def pow2NegUpTo (r : Nat) : Nat → Nat
  | 0 => 2^63
  | t+1 => pow2NegStep r (pow2NegUpTo r t) (t+1)

/-- `E(r)`, the computed `2^63 2^(-r/2^48)`. -/
def pow2Neg (r : Nat) : Nat := pow2NegUpTo r 12

/-- `x = ceil((2 k m 2^60 + m^2) / 2^72)` with `m = J + 1`. -/
def exponent (k J : Nat) : Nat :=
  let m := J+1
  (2*k*m*2^60 + m*m + 2^72 - 1) / 2^72

/-- `(n, E)`: the acceptance probability is `E / 2^(n+63)`. -/
def threshold (k J : Nat) : Nat × Nat :=
  let x := exponent k J
  (x / 2^48, pow2Neg (x % 2^48))

noncomputable def acceptance (k J : Nat) : ℝ≥0∞ :=
  ((threshold k J).2 : ℝ≥0∞) / 2^((threshold k J).1 + 63)

noncomputable def shellMass (k : Nat) : ℝ≥0∞ := (2^(k^2+1))⁻¹

/-- Mass of one complete proposal accepting `(k,J)`. -/
noncomputable def acceptedMass (kJ : Nat × Nat) : ℝ≥0∞ :=
  if kJ.1 ≤ K ∧ kJ.2 < 2^60 then shellMass kJ.1 * (2^60)⁻¹ * acceptance kJ.1 kJ.2 else 0

/-- Total accepted mass `s` of one complete proposal. -/
noncomputable def success : ℝ≥0∞ := ∑' kJ, acceptedMass kJ

/-- One complete proposal; `none` is rejection. -/
noncomputable def proposal : Law (Option (Nat × Nat))
  | none => 1 - success
  | some kJ => acceptedMass kJ

/-- The first accepted outcome of `n` independent proposals, or `none`. -/
noncomputable def firstSuccess (p : Law (Option X)) : Nat → Law (Option X)
  | 0, none => 1
  | 0, some _ => 0
  | n+1, none => p none * firstSuccess p n none
  | n+1, some x => p (some x) + p none * firstSuccess p n (some x)

theorem firstSuccess_none (p : Law (Option X)) (n : Nat) :
    firstSuccess p n none = p none ^ n := by
  induction n with
  | zero => simp [firstSuccess]
  | succ n ih => rw [firstSuccess,ih,pow_succ,mul_comm]

theorem firstSuccess_some (p : Law (Option X)) (n : Nat) (x : X) :
    firstSuccess p n (some x) = p (some x) * ∑ i ∈ Finset.range n, p none ^ i := by
  induction n with
  | zero => simp [firstSuccess]
  | succ n ih =>
    rw [firstSuccess,ih,Finset.sum_range_succ',pow_zero,mul_add,mul_one,add_comm,
      Finset.mul_sum,Finset.mul_sum,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring

/-- The bounded K2 law of one coordinate: `none` is FAIL. -/
noncomputable def attemptsLaw : Law (Option (Nat × Nat)) := firstSuccess proposal M

theorem attemptsLaw_none : attemptsLaw none = (1 - success) ^ M := firstSuccess_none _ _

theorem attemptsLaw_some (kJ : Nat × Nat) :
    attemptsLaw (some kJ) = acceptedMass kJ * ∑ i ∈ Finset.range M, (1 - success) ^ i :=
  firstSuccess_some _ _ _

end OpenDPKernels
