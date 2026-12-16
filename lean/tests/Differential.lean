import OpenDPKernels.Implementation.ChaCha
import OpenDPKernels.Implementation.Entropy
import OpenDPKernels.Implementation.FixedWidth
import OpenDPKernels.Mechanism.Gaussian

open OpenDP OpenDPKernels

/-! Differential check of the Lean definitions against the native host
kernels. Run from the `lean/` directory after building and running `tests/native/diff.cpp`:

    clang++ -std=c++17 -O2 -fno-fast-math -ffp-contract=off \
      -I ../native/detail tests/native/diff.cpp -o build/diff
    ./build/diff > build/diff.txt
    lake env lean tests/Differential.lean

Checked: the threshold `(n, E)` of `(k, J)`; the profile `R = floor(clip 2^42/a)`
(exact, from the binary32 `a`), `I_R`, the r̂ relative-error validation and
acceptance of the profile by `makeFloatIndices`; the aligned, clamped center; and the
finalizer index at full depth, and at the first lazy depth that resolves
(which must equal the full-depth index of the same `J`); the fixed-width
mirrors (`k2Exponent`, `k2Pow2Neg`, `normalizedResolve`, `clipRelease`, `normalizedIndexToF32`) on
those lines and on raw edge words (X, W); and whole coordinates on the entropy
stream (R): the producer from `preload`, its exported tail and trace, and the
finalizer from the resumed tail, against `runStream`, `exportTail`, `tracePack`,
`finalizeProg` and `releaseStream`. Host only: this says nothing about the device. -/

/-- The exact value of a positive normal binary32 from its bits. -/
def f32Value (bits : Nat) : ℚ :=
  let m : ℚ := (bits % 2^23 + 2^23 : Nat)
  let e : ℤ := ((bits / 2^23) % 256 : Nat) - 150
  if 0 ≤ e then m * 2^e.toNat else m / 2^(-e).toNat

/-- The current profile: the grid radius and the validated `r̂`. -/
structure ParsedProfile where
  R : ℤ
  rhat : Float

/-- A three-coordinate float domain with finite bounds. -/
def testDomain : VectorDomain (FloatDomain Float) :=
  { elementDomain := { bounds := ⟨some (-1.0e308), some 1.0e308⟩ }, size := some 3 }

/-- `encodeF32` and its fixed-width mirror both give `expect`. -/
def checkF32 (line : String) (ma : Nat) (s I : ℤ) (expect : Option UInt32) : IO Unit := do
  unless encodeF32 ma s I == expect do
    throw (IO.userError s!"binary32 mismatch: {line} lean {encodeF32 ma s I}")
  unless normalizedIndexToF32 rnF32Bits ma s I == expect.map UInt32.toNat do
    throw (IO.userError s!"binary32 mirror mismatch: {line}")

#eval show IO Unit from do
  let text ← IO.FS.readFile "build/diff.txt"
  let mut prof : Option ParsedProfile := none
  let mut thresholdCount := 0
  let mut profileCount := 0
  let mut centerCount := 0
  let mut indexCount := 0
  let mut lazyCount := 0
  let mut chachaCount := 0
  let mut acceptCount := 0
  let mut f32Count := 0
  let mut resolveCount := 0
  let mut shellCount := 0
  let mut deriveCount := 0
  let mut wordCount := 0
  let mut coordCount := 0
  for line in text.splitOn "\n" do
    let w := (line.splitOn " ").toArray
    if w.size == 0 || line.isEmpty then continue
    let nat (i : Nat) : Nat := (w[i]!.toNat?).getD 0
    let int (i : Nat) : ℤ := (w[i]!.toInt?).getD 0
    match w[0]! with
    | "T" =>
      unless threshold (nat 1) (nat 2) == (nat 3, nat 4) do
        throw (IO.userError s!"threshold mismatch: {line}")
      let x := k2Exponent (nat 1) (nat 2 + 1)
      unless (x.1, k2Pow2Neg x.2) == (nat 3, nat 4) do
        throw (IO.userError s!"fixed-width threshold mirror mismatch: {line}")
      thresholdCount := thresholdCount + 1
    | "P" =>
      let a := f32Value (nat 1)
      let clip := Float.ofBits (UInt64.ofNat (nat 2))
      let some clipq := decodeFloat clip | throw (IO.userError s!"clip: {line}")
      let R : ℤ := ⌊clipq * 2^gridBits / a⌋
      let t := gridBits - nat 3
      unless R == int 4 do throw (IO.userError s!"R mismatch: {line}")
      unless outIndex R t R == int 5 do throw (IO.userError s!"I_R mismatch: {line}")
      unless clipRelease R t == int 5 do throw (IO.userError s!"clip_release mirror mismatch: {line}")
      let rhat := Float.ofBits (UInt64.ofNat (nat 6))
      unless (makeFloatIndices testDomain 3 clip rhat a R.toNat t).isSome do
        throw (IO.userError s!"profile rejected by makeFloatIndices: {line}")
      let ab := nat 1
      unless (makeF32 testDomain 3 clip rhat (ab % 2^23 + 2^23) ((ab / 2^23 % 256 : Nat) - 150) R.toNat t).isSome do
        throw (IO.userError s!"profile rejected by makeF32: {line}")
      prof := some ⟨R, rhat⟩
      profileCount := profileCount + 1
    | "C" =>
      let some pr := prof | throw (IO.userError "C before P")
      let clip := Float.ofBits (UInt64.ofNat (nat 2))
      let some clipq := decodeFloat clip | throw (IO.userError s!"clip: {line}")
      let mu := Float.ofBits (UInt64.ofNat (nat 4))
      let c := clampCenter pr.R.toNat (alignCoord clip (-clip) pr.rhat clipq mu)
      unless c == int 5 do throw (IO.userError s!"center mismatch: {line} (Lean {c})")
      centerCount := centerCount + 1
    | "I" =>
      let some pr := prof | throw (IO.userError "I before P")
      let t := gridBits - nat 3
      let N := gridIndex (int 4) ((nat 5, nat 6), nat 7 == 0)
      unless outIndex pr.R t N == int 8 do
        throw (IO.userError s!"index mismatch: {line} (Lean {outIndex pr.R t N})")
      indexCount := indexCount + 1
    | "L" =>
      let some pr := prof | throw (IO.userError "L before P")
      let t := gridBits - nat 1
      let N := gridIndex (int 2) ((nat 3, nat 4), nat 5 == 0)
      unless outIndex pr.R t N == int 7 do
        throw (IO.userError s!"lazy index mismatch: {line} (Lean {outIndex pr.R t N})")
      lazyCount := lazyCount + 1
    | "D" =>
      let sigma := Float.ofBits (UInt64.ofNat (nat 1))
      let clip := Float.ofBits (UInt64.ofNat (nat 2))
      let p := nat 3
      let a := deriveScale sigma
      unless a.map Float32.toBits == (if nat 4 == 1 then some (UInt32.ofNat (nat 5)) else none) do
        throw (IO.userError s!"scale mismatch: {line}")
      unless (makeGaussian testDomain 3 sigma clip p).isSome == (nat 6 == 1) do
        throw (IO.userError s!"profile acceptance mismatch: {line}")
      if nat 6 == 1 then
        let some a32 := a | throw (IO.userError s!"no scale: {line}")
        let some (ma, ea) := scaleBits a32.toBits | throw (IO.userError s!"scale bits: {line}")
        let some cq := decodeFloat clip | throw (IO.userError s!"clip: {line}")
        let R := ⌊cq * 2^gridBits / scaleOf ma ea⌋
        let rhat := 4398046511104.0 / a32.toFloat
        unless R == int 7 && rhat.toBits.toNat == nat 8 do
          throw (IO.userError s!"derived profile mismatch: {line}")
      deriveCount := deriveCount + 1
    | "Z" =>
      let some pr := prof | throw (IO.userError "Z before P")
      let t := gridBits - nat 1
      let r := resolveIndex pr.R t (int 2) (nat 3) (nat 4 / 2^(60 - nat 6)) (nat 6) (nat 5 == 1)
      let expect : Option ℤ := if nat 7 == 1 then some (int 8) else none
      unless r == expect do throw (IO.userError s!"resolve mismatch: {line} (Lean {r})")
      let c := normalizedResolve pr.R (rnEven pr.R t) t (int 2) (nat 3) (nat 4 / 2^(60 - nat 6)) (nat 6) (nat 5 == 1)
      unless (if c.2 then some c.1 else none) == expect do
        throw (IO.userError s!"int64 resolve mirror mismatch: {line}")
      resolveCount := resolveCount + 1
    | "Q" =>
      let some pr := prof | throw (IO.userError "Q before P")
      let t := gridBits - nat 1
      let r := lazyIndex pr.R t (int 2) (nat 3) (nat 4) (nat 5 == 1) (nat 6)
      unless r == (int 8, nat 7) do throw (IO.userError s!"finalizer mismatch: {line} (Lean {r})")
      resolveCount := resolveCount + 1
    | "S" =>
      let expect : Option Nat := if nat 2 == 1 then some (nat 3) else none
      unless nativeShell (nat 1) == (if nat 1 < shellRunLimit then expect else none) &&
          (nat 1 < shellRunLimit → shellOfRun (nat 1) == expect) do
        throw (IO.userError s!"shell mismatch: {line}")
      shellCount := shellCount + 1
    | "U" =>
      let key : Array UInt32 := (List.range 8).toArray.map fun i => UInt32.ofNat (nat (i+1))
      let u := ChaCha.groupedUnit key (nat 9) (nat 10)
      let lo := u[0]!.toNat + u[1]!.toNat * 2^32
      let hi := u[2]!.toNat + u[3]!.toNat * 2^32
      unless lo == nat 11 && hi == nat 12 do throw (IO.userError s!"ChaCha unit mismatch: {line}")
      chachaCount := chachaCount + 1
    | "K" =>
      let leaf : Array UInt32 := (List.range 8).toArray.map fun i => UInt32.ofNat (nat (i+1))
      let key : Array UInt32 := (List.range 8).toArray.map fun i => UInt32.ofNat (nat (i+9))
      unless ChaCha.deriveKey leaf == key do throw (IO.userError s!"key derivation mismatch: {line}")
      chachaCount := chachaCount + 1
    | "F" =>
      let ab := nat 1
      let ma := ab % 2^23 + 2^23
      let s := outExponent ((ab / 2^23 % 256 : Nat) - 150) (gridBits - nat 2)
      checkF32 line ma s (int 3) (if nat 4 == 1 then some (UInt32.ofNat (nat 5)) else none)
      f32Count := f32Count + 1
    | "G" =>
      checkF32 line (nat 1) (int 2) (int 3) (if nat 4 == 1 then some (UInt32.ofNat (nat 5)) else none)
      f32Count := f32Count + 1
    | "A" =>
      let k := nat 1
      let J := nat 2
      let V := nat 3 * 2^64 + nat 4
      let acc := nat 5 == 1
      unless nativeDecision k J V == acc && decide (V < (threshold k J).2) == acc &&
          (!acc || earlyAccept k J V == (nat 6 == 2)) do
        throw (IO.userError s!"acceptance mismatch: {line}")
      acceptCount := acceptCount + 1
    | "X" =>
      let k := nat 1
      let m := nat 2
      unless k2Exponent k m == (nat 3, nat 4) do throw (IO.userError s!"k2_exponent mirror mismatch: {line}")
      unless m == 0 || (exponent k (m - 1) / 2^48, exponent k (m - 1) % 2^48) == (nat 3, nat 4) do
        throw (IO.userError s!"exponent mismatch: {line}")
      wordCount := wordCount + 1
    | "W" =>
      unless k2Pow2Neg (nat 1) == nat 2 && pow2Neg (nat 1) == nat 2 do
        throw (IO.userError s!"k2_pow2_neg mismatch: {line}")
      wordCount := wordCount + 1
    | "R" =>
      let ma := nat 1
      let oe := int 2
      let Rc := int 3
      let t := nat 4
      let C := int 5
      let nu := nat 16
      let units : Array (Nat × Nat) := (Array.range nu).map fun c => (nat (17 + 2 * c), nat (18 + 2 * c))
      let U : Nat → Nat × Nat := fun c => units.getD c (0, 0)
      let ψ := encodeF32 ma oe
      let prod := runStream U (attemptsProg proposalProg M) (preload U)
      let expect : Option UInt32 := if nat 12 == 1 then some (UInt32.ofNat (nat 13)) else none
      match prod.1 with
      | none =>
        unless nat 6 == 0 && releaseStream U ψ Rc t C == none do
          throw (IO.userError s!"coordinate: producer failure mismatch: {line}")
      | some (k, P, d) =>
        unless nat 6 == 1 && k == nat 7 && P * 16 + d / 4 == nat 8 do
          throw (IO.userError s!"coordinate: proposal mismatch: {line} (Lean {k} {P} {d})")
        unless exportTail prod.2 == (nat 9, nat 11, nat 10) do
          throw (IO.userError s!"coordinate: exported tail mismatch: {line} (Lean {exportTail prod.2})")
        let some tr := tracePack k (P * 16 + d / 4) (exportTail prod.2)
          | throw (IO.userError s!"coordinate: trace_pack failed: {line}")
        let u := traceUnpack tr
        let fin := runStream U (finalizeProg ψ Rc t C (some (u.1, u.2.1 / 16, u.2.1 % 16 * 4))) (resumeTail u.2.2)
        unless fin.1 == some expect && fin.2.counter == nat 14 && fin.2.avail == nat 15 do
          throw (IO.userError s!"coordinate: finalizer mismatch: {line} (Lean {fin.1} {fin.2.counter} {fin.2.avail})")
        unless releaseStream U ψ Rc t C == some expect do
          throw (IO.userError s!"coordinate mismatch: {line}")
      coordCount := coordCount + 1
    | _ => throw (IO.userError s!"unexpected line: {line}")
  IO.println s!"Differential checks passed: {thresholdCount} thresholds, {profileCount} profiles, {centerCount} centers, {indexCount} indices, {lazyCount} lazy resolutions, {chachaCount} ChaCha20 units/keys, {acceptCount} acceptance tapes, {f32Count} binary32 encodings, {resolveCount} resolve/finalizer steps, {shellCount} shell runs, {deriveCount} derived profiles, {wordCount} raw word kernels, {coordCount} end-to-end coordinates"
