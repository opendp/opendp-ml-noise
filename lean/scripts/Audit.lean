import OpenDPKernels

/-! Axiom audit: every declaration of a `OpenDPKernels.*` module depends only on
`propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no new axioms).
Run with `lake env lean scripts/Audit.lean`. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut count : Nat := 0
  for (name, _) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let some mod := env.header.moduleNames[idx.toNat]? | continue
    unless (`OpenDPKernels).isPrefixOf mod do continue
    for ax in ← Lean.collectAxioms name do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{name}: unapproved axiom {ax}"
    count := count + 1
  logInfo m!"Axiom audit: {count} declarations use only propext, Classical.choice, Quot.sound"
