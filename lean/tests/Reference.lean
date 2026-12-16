import OpenDPKernels.Mechanism.Alignment
import OpenDPKernels.Mechanism.Output

open OpenDP OpenDPKernels
open OpenDP.Sampling (Byte)

/-! Executable checks of the eager reference sampler on fixed tapes.
These check the byte-level reading order of the reference semantics only;
they say nothing about the native sampler's stream layout. -/

private def zeros (n : Nat) : List Byte := List.replicate n 0
private def ones (n : Nat) : List Byte := List.replicate n 255

#eval show IO Unit from do
  -- Shell 0 (first geometric byte is high), J = 0, V = 0 < E: accept.
  -- Sign byte 200 is not below 128, so the sign is negative: index C - 1.
  let accept : List Byte := [200] ++ zeros 8 ++ zeros 8 ++ [200, 42]
  unless (releaseSampler id 10).logical accept == some (some 9, [42]) do
    throw (IO.userError "accepting path")
  -- Positive sign: index C + 2^42 k + J / 2^18 with k = 0, J = 0.
  let positive : List Byte := [200] ++ zeros 8 ++ zeros 8 ++ [0, 42]
  unless (releaseSampler id 10).logical positive == some (some 10, [42]) do
    throw (IO.userError "positive sign")
  -- Geometric run 3 is not a square: reject, then accept on the next attempt.
  let retry : List Byte := [0, 0, 0, 200] ++ accept
  unless (releaseSampler id 10).logical retry == some (some 9, [42]) do
    throw (IO.userError "rejected shell")
  -- V = 2^63 - 1 is not below E(1) < 2^63: reject the comparison.
  let rejectV : List Byte := [200] ++ zeros 8 ++ ones 8 ++ accept
  unless (releaseSampler id 10).logical rejectV == some (some 9, [42]) do
    throw (IO.userError "rejected comparison")
  -- Shell 1 (run 1 = 1²): J = 0 gives D = 2^42.
  let shell1 : List Byte := [0, 200] ++ zeros 8 ++ zeros 8 ++ [0, 42]
  unless (releaseSampler id 0).logical shell1 == some (some (2^42), [42]) do
    throw (IO.userError "shell one")
  -- M = 64 rejected proposals give FAIL.
  let fail : List Byte := (List.range 64).flatMap (fun _ => [0, 0, 0, 200]) ++ [42]
  unless (releaseSampler id 10).logical fail == some (none, [42]) do
    throw (IO.userError "FAIL after M attempts")
  -- Vector: two coordinates, both accept.
  let vec : List Byte := accept.dropLast ++ positive
  match (vectorSampler (d := 2) id ![10, 20]).logical vec with
  | some (some v, [42]) =>
    unless v 0 == 9 && v 1 == 20 do throw (IO.userError "vector values")
  | _ => throw (IO.userError "vector path")
  -- The measurement: validation, the R = 0 branch, and lattice indices.
  let dom : VectorDomain (IntDomain Int) := { elementDomain := {}, size := some 2 }
  unless (makeIndices dom 3 1000 3).isNone && (makeIndices dom 2 1000 0).isNone &&
      (makeIndices dom 2 (2^60) 3).isNone do
    throw (IO.userError "validation")
  match makeIndices dom 2 0 3, makeIndices dom 2 1000 3 with
  | some m0, some m =>
    -- R = 0: the constant zero vector, reading no bytes and never failing.
    unless (m0.eval ([5, -7] : List Int)).logical [42] == some (some [0, 0], [42]) do
      throw (IO.userError "R = 0 branch")
    -- Center 5000 clamps to R = 1000; N = 999 (negative sign) gives
    -- I = RN_even(1999/16) = 125, and N = 20 gives I = RN_even(41/16) = 3.
    unless (m.eval ([5000, 20] : List Int)).logical vec == some (some [125, 3], [42]) do
      throw (IO.userError "measurement indices")
  | _, _ => throw (IO.userError "valid configuration rejected")
  -- End to end: binary64 alignment with a = 1, r̂ = 2^42, clip = 1, R = 2^42,
  -- t = 20. Inputs 0.5 and -0.25 align to C0 = 2^41 and -2^40; 3.0 clamps to
  -- clip and aligns to 2^42 = R. Both coordinates are then released.
  let fdom : VectorDomain (FloatDomain Float) :=
    { elementDomain := { bounds := ⟨some (-1.0e300), some 1.0e300⟩ }, size := some 2 }
  -- Unbounded (nonfinite-admitting) domains and a mis-rounded r̂ are rejected.
  unless (makeFloatIndices { elementDomain := {}, size := some 2 } 2 1.0 4398046511104.0 1 (2^42) 20).isNone &&
      (makeFloatIndices fdom 2 1.0 4398046515000.0 1 (2^42) 20).isNone do
    throw (IO.userError "domain and r̂ validation")
  let rhat : Float := 4398046511104.0
  unless (makeFloatIndices fdom 2 (-1.0) rhat 1 (2^42) 20).isNone &&
      (makeFloatIndices fdom 2 1.0 rhat 0 (2^42) 20).isNone do
    throw (IO.userError "alignment validation")
  match makeFloatIndices fdom 2 1.0 rhat 1 (2^42) 20, makeAlignment fdom 2 1.0 rhat 1 with
  | some m, some f =>
    unless (show List Int from f.eval ([0.5, -0.25] : List Float)) == ([2^41, -2^40] : List Int) &&
        (show List Int from f.eval ([3.0, -1.0e-300] : List Float)) == ([2^42, 0] : List Int) do
      throw (IO.userError "alignment values")
    -- N = 2^41 - 1 (negative sign): I = RN_even((2^42 - 1)/2^21) = 2^21;
    -- N = -2^40 (positive sign, D = 0): I = RN_even((1 - 2^41)/2^21) = -2^20.
    let expected : List Int := [2097152, -1048576]
    unless (m.eval ([0.5, -0.25] : List Float)).logical vec == some (some expected, [42]) do
      throw (IO.userError "end-to-end release")
  | _, _ => throw (IO.userError "valid end-to-end configuration rejected")
  -- Binary32 output: a = 1 = 2^23 2^-23, p = 22, so I 2^-22: 0.5 and -0.25.
  -- A non-24-bit mantissa, a scale whose index-1 release overflows (E2) and a
  -- subnormal scale are rejected.
  unless (makeF32 fdom 2 1.0 rhat (2^23 - 1) (-22) (2^42) 20).isNone &&
      (makeF32 fdom 2 1.0 rhat (2^23) 200 (2^42) 20).isNone &&
      (makeF32 fdom 2 1.0 rhat (2^23) (-150) (2^42) 20).isNone do
    throw (IO.userError "binary32 profile validation")
  match makeF32 fdom 2 1.0 rhat (2^23) (-23) (2^42) 20 with
  | some m =>
    let expected : List UInt32 := [0x3F000000, 0xBE800000]
    unless (m.eval ([0.5, -0.25] : List Float)).logical vec == some (some expected, [42]) do
      throw (IO.userError "end-to-end binary32 release")
  | none => throw (IO.userError "valid binary32 configuration rejected")
  IO.println "Reference checks passed"
