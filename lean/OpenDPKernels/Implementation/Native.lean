module

public import OpenDPKernels.Implementation.Reference
public import OpenDPKernels.Implementation.Resolve
public import OpenDPKernels.Implementation.Accept

@[expose] public section

/-! The sampler with the native decision procedures, and its law.

`nativeRelease` follows the structure of the native per-coordinate sampler
(`proposal_step`, `finalize_normalized`): the shell of a run capped at `K²+1`
(`nativeShell`), the byte-filtered acceptance of `k2_accept_core`
(`nativeDecision`), which records whether it accepted early on a 16-bit prefix
of `V` (an 8-bit prefix of `J` is then packed) or after reading all of `J`,
a shared budget of `M = 64` failed shell draws and rejections, a sign, and the
lazy finalizer `lazyIndex` starting at the packed depth (8 or 60).

Each draw is a full-width uniform value: `J` on `[0,2^60)`, `V` on
`[0,2^(n+63))`. The native code reads fewer bits (it stops at the first
deciding byte of `V`, and after an early accept draws the rest of `J` in
nibbles after the sign). That the unread bits do not matter is proved
deterministically: `nativeDecision` and `lazyIndex` equal the full-width
functions of every completion (`nativeDecision_eq`, `resolveIndex_spec`,
`lazyIndex_spec`). The `Sampler` here reads whole fields; the bit-level
reading order is formalized in `OpenDPKernels.Implementation.BitTape` and `OpenDPKernels.Implementation.Programs`
(`eager_releaseProg`, `releaseTape_law`).

`nativeRelease_law`: the law is exactly `release`, so every privacy theorem
for `release` applies to it. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler

/-! ### The capped shell run -/

/-- `NATIVE_SHELL_RUN_LIMIT = K² + 1`. -/
def shellRunLimit : Nat := K * K + 1

/-- `sample_k_binary_run_once` on a leading-ones run `g`, read with
    `draw_ones_run(limit = K²+1)`: the run is `min g limit` and terminates iff
    `g < limit`; runs below 8 use the square mask `{0, 1, 4}`. -/
def nativeShell (g : Nat) : Option Nat :=
  let n := min g shellRunLimit
  if n < 8 then (if n = 0 ∨ n = 1 ∨ n = 4 then some (if n = 4 then 2 else n) else none)
  else if g < shellRunLimit ∧ n.sqrt * n.sqrt = n ∧ n.sqrt ≤ K then some n.sqrt else none

theorem nativeShell_eq (g : Nat) : nativeShell g = shellOfRun g := by
  unfold nativeShell shellOfRun
  have hK : 8 ≤ shellRunLimit := by unfold shellRunLimit K; norm_num
  by_cases hg : g < 8
  · rw [min_eq_left (by omega)]
    interval_cases g <;> decide +kernel
  · have h8 : ¬ min g shellRunLimit < 8 := by omega
    simp only [h8, ↓reduceIte]
    by_cases hl : g < shellRunLimit
    · rw [min_eq_left hl.le]
      simp only [hl, true_and]
    · have hn : ¬ (g.sqrt * g.sqrt = g ∧ g.sqrt ≤ K) := by
        rintro ⟨hs,hk⟩
        have : g ≤ K * K := hs ▸ Nat.mul_le_mul hk hk
        unfold shellRunLimit at hl
        omega
      simp only [hl, false_and, hn, ↓reduceIte]

/-! ### The native-order sampler -/

/-- Whether `k2_accept_core` accepts on the 16-bit table filter (then only 8 bits
    of `J` are packed and the rest are drawn by the finalizer). -/
def earlyAccept (k J V : Nat) : Bool :=
  let L := (threshold k J).1 + 63
  let A := rowAccept k (J / 2^52)
  let R1 := rowReject k (J / 2^52) - 1
  decide (k < 4) && (decide (V / 2^(L-8) < A / 2^8) ||
    (decide (¬ R1 / 2^8 < V / 2^(L-8)) && decide (V / 2^(L-16) < A)))

/-- Depth of the packed `J` prefix: 8 after an early accept, else 60. -/
def packedDepth (early : Bool) : Nat := if early then 8 else 60

/-- `k2_accept_core`: on acceptance, whether it was early. -/
def nativeAccept (k J : Nat) : Sampler (Option Bool) :=
  map (fun V : Fin (2^((threshold k J).1 + 63)) =>
      if nativeDecision k J V.val then some (earlyAccept k J V.val) else none)
    (uniformBelow _ (Nat.two_pow_pos _))

/-- `proposal_step`: capped shell run, `J`, acceptance. -/
def nativeProposal : Sampler (Option ((Nat × Nat) × Bool)) :=
  (map nativeShell geom).bind fun
    | none => Sampler.pure none
    | some k => (uniformBelow (2^60) (Nat.two_pow_pos _)).bind fun J =>
        map (Option.map fun e => ((k, J.val), e)) (nativeAccept k J.val)

/-- The shared failure budget: at most `n` failed shells or rejections. -/
def nativeAttempts : Nat → Sampler (Option ((Nat × Nat) × Bool))
  | 0 => Sampler.pure none
  | n+1 => nativeProposal.bind fun
    | none => nativeAttempts n
    | some x => Sampler.pure (some x)

/-- The accepted trace and the sign (`true`: nonnegative, as in `gridIndex`). -/
def nativeSigned : Sampler (Option (((Nat × Nat) × Bool) × Bool)) :=
  (nativeAttempts M).bind fun
    | none => Sampler.pure none
    | some x => map (fun s => some (x, s)) lazyFair

/-- One coordinate: the lazy finalizer from the packed depth, then `ψ`. -/
def nativeRelease {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ) : Sampler (Option Out) :=
  map (Option.map fun x =>
      ψ (lazyIndex R t C x.1.1.1 x.1.1.2 (!x.2) (packedDepth x.1.2)).1) nativeSigned

/-! ### Its law -/

theorem nativeProposal_law :
    (map (Option.map Prod.fst) nativeProposal).law = proposalSampler.law := by
  have hs : map nativeShell geom = shellSampler := by
    unfold shellSampler
    rw [show nativeShell = shellOfRun from funext nativeShell_eq]
  unfold nativeProposal proposalSampler
  rw [law_map_bind, hs]
  apply law_bind_congr _ _ _ _ rfl
  rintro (_ | k)
  · exact law_map_pure _ _
  · simp only
    rw [law_map_bind]
    apply law_bind_congr _ _ _ _ rfl
    intro J
    unfold nativeAccept acceptSampler Sampler.threshold
    rw [law_map_map, law_map_map, law_map_map]
    congr 2
    funext V
    rw [nativeDecision_eq k J.val V.val J.isLt V.isLt]
    by_cases h : V.val < (threshold k J.val).2 <;> simp [h]

theorem nativeAttempts_law (n : Nat) :
    (map (Option.map Prod.fst) (nativeAttempts n)).law = (attemptsSampler n).law := by
  induction n with
  | zero => exact law_map_pure _ _
  | succ n ih =>
    unfold nativeAttempts attemptsSampler
    rw [law_map_bind]
    have hk : ∀ a : Option ((Nat × Nat) × Bool),
        (map (Option.map Prod.fst) (match a with
          | none => nativeAttempts n
          | some x => Sampler.pure (some x))).law =
        (match Option.map Prod.fst a with
          | none => attemptsSampler n
          | some kJ => Sampler.pure (some kJ)).law := by
      rintro (_ | x)
      · exact ih
      · exact law_map_pure _ _
    rw [law_bind_congr _ _ _ _ rfl hk]
    refine (law_bind_map nativeProposal (Option.map Prod.fst) (fun b => match b with
      | none => attemptsSampler n
      | some kJ => Sampler.pure (some kJ))).symm.trans ?_
    exact law_bind_congr _ _ _ _ nativeProposal_law fun _ => rfl

theorem nativeSigned_law :
    (map (Option.map fun x => (x.1.1, x.2)) nativeSigned).law = signedSampler.law := by
  unfold nativeSigned signedSampler
  rw [law_map_bind]
  have hk : ∀ a : Option ((Nat × Nat) × Bool),
      (map (Option.map fun x : ((Nat × Nat) × Bool) × Bool => (x.1.1, x.2)) (match a with
        | none => Sampler.pure none
        | some x => map (fun s => some (x, s)) lazyFair)).law =
      (match Option.map Prod.fst a with
        | none => Sampler.pure none
        | some kJ => map (fun s => some (kJ, s)) lazyFair).law := by
    rintro (_ | x)
    · exact law_map_pure _ _
    · exact law_map_map _ _ _
  rw [law_bind_congr _ _ _ _ rfl hk]
  refine (law_bind_map (nativeAttempts M) (Option.map Prod.fst) (fun b => match b with
    | none => Sampler.pure none
    | some kJ => map (fun s => some (kJ, s)) lazyFair)).symm.trans ?_
  exact law_bind_congr _ _ _ _ (nativeAttempts_law M) fun _ => rfl

/-- **The native-order sampler has the law of `release`**, with the output index
    `I = outIndex R t N` of the grid position `N`. -/
theorem nativeRelease_law {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (C : ℤ) : (nativeRelease ψ R t C).law = release (fun N => ψ (outIndex R t N)) C := by
  rw [← releaseSampler_law]
  have hf : (Option.map fun x : ((Nat × Nat) × Bool) × Bool =>
      ψ (lazyIndex R t C x.1.1.1 x.1.1.2 (!x.2) (packedDepth x.1.2)).1) =
      fun o => Option.map (fun x => ψ (outIndex R t (gridIndex C x)))
        (Option.map (fun x : ((Nat × Nat) × Bool) × Bool => (x.1.1, x.2)) o) := by
    funext o
    cases o with
    | none => rfl
    | some x =>
      simp only [Option.map_some]
      rw [lazyIndex_spec R t hR ht C _ _ _ _ (by unfold packedDepth; split <;> omega), Bool.not_not]
  unfold nativeRelease releaseSampler
  rw [hf, ← law_map_map]
  exact law_bind_congr _ _ _ _ nativeSigned_law fun _ => rfl

end OpenDPKernels
