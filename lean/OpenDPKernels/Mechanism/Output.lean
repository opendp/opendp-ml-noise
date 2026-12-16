module

public import OpenDPKernels.Mechanism.Alignment

@[expose] public section

/-! Binary32 output of the release (`normalized_index_to_f32`).

The native release of an index `I` is `RN_even,24(m_a |I|) 2^(e_a - p)` with the
sign of `I`, where `a = m_a 2^e_a` is the public binary32 scale (`2^23 ≤ m_a < 2^24`)
and `p = 42 - t`. It is deterministic postprocessing of the index release, so the
privacy guarantee of `makeFloatIndices` carries over unchanged. The encoding below is an
integer-arithmetic mirror of the native routine: `OpenDPKernels.Implementation.FixedWidth` proves it
equal to the native integer steps (`normalizedIndexToF32_eq`) given IEEE
round-to-nearest-even conversion of a `uint64_t`, and `tests/k2_diff.lean`
checks it against the native bits. `round24` is not tied to an IEEE binary32
model. -/

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)

/-- The released binary32 vector: `none` (FAIL) if the index release failed or a
    coordinate is not a normal binary32. -/
def releaseF32 (ma : Nat) (s : Int) (o : Option (List ℤ)) : Option (List UInt32) :=
  o.bind (List.mapM (encodeF32 ma s))

/-- The end-to-end measurement with binary32 output. Validates, as
    `normalized_profile_new` does, that `a = m_a 2^e_a` is a positive normal
    binary32 (`2^23 ≤ m_a < 2^24`, `-149 ≤ e_a ≤ 104`) and condition E2: the
    extreme nonzero releases (index 1 and the clip index) are normal binary32. -/
def makeF32 (domain : VectorDomain (FloatDomain Float)) (dim : Nat) (clip rhat : Float)
    (ma : Nat) (ea : Int) (R t : Nat) :
    Option (VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat)
      (Option (List UInt32))) :=
  if 2^23 ≤ ma ∧ ma < 2^24 ∧ -149 ≤ ea ∧ ea ≤ 104 ∧ (R = 0 ∨ ((encodeF32 ma (outExponent ea t) 1).isSome ∧
      (encodeF32 ma (outExponent ea t) (outIndex R t R)).isSome)) then
    (makeFloatIndices domain dim clip rhat (scaleOf ma ea) R t).map fun m =>
      m.postprocess (releaseF32 ma (outExponent ea t))
  else none

/-- **End to end, binary32 output.** The guarantee of `makeFloatIndices_public` with
    `a = m_a 2^e_a`, for the released binary32 vectors. -/
theorem makeF32_public (domain : VectorDomain (FloatDomain Float)) (dim : Nat)
    (clip rhat : Float) (ma : Nat) (ea : Int) (R t : Nat)
    (m : VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat)
      (Option (List UInt32)))
    (h : makeF32 domain dim clip rhat ma ea R t = some m) (c : ℚ)
    (hc : decodeFloat clip = some c) (x y : List Float) (hx : Domain.member m.inputDomain x)
    (hy : Domain.member m.inputDomain y) (Δ : ℚ)
    (hxy : MetricSpace.close m.inputDomain m.inputMetric x y Δ) :
    let a := scaleOf ma ea
    ZCDP.Holds (rhoHat dim ((Δ + (ceilSqrt dim : ℚ) * (a / 2^gridBits +
        2 * (2 * unitRoundoff + unitRoundoff^2) * c)) * (2^gridBits / a)))
        (m.eval x).law (m.eval y).law ∧
      ZCDP.Holds (rhoHat dim ((Δ + (ceilSqrt dim : ℚ) * (a / 2^gridBits +
        2 * (2 * unitRoundoff + unitRoundoff^2) * c)) * (2^gridBits / a)))
        (m.eval y).law (m.eval x).law := by
  intro a
  unfold makeF32 at h
  split_ifs at h
  obtain ⟨m0, h0, rfl⟩ := Option.map_eq_some_iff.mp h
  have hp := makeFloatIndices_public domain dim clip rhat a R t m0 h0 c hc x y hx hy Δ hxy
  have hnx := m0.normalized x hx
  have hny := m0.normalized y hy
  change ZCDP.Holds _ (Sampler.map _ (m0.eval x)).law (Sampler.map _ (m0.eval y)).law ∧
    ZCDP.Holds _ (Sampler.map _ (m0.eval y)).law (Sampler.map _ (m0.eval x)).law
  rw [Compact.Sampler.map_law_push, Compact.Sampler.map_law_push]
  exact ⟨ZCDP.push _ _ _ hnx hny _ hp.1, ZCDP.push _ _ _ hny hnx _ hp.2⟩

end OpenDPKernels
