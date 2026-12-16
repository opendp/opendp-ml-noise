module

public import OpenDPKernels.Implementation.Programs

@[expose] public section

/-! The whole native coordinate as one bit program, and its resources.

`releaseProg` runs the producer (`proposal_step` under the failure budget) and
then `finalize_normalized`. Every path reads a bounded number of bits (PRIVACY.md
Lemma 5.6) in fields of the native widths.

`eager_releaseProg`: the eager law of this program, where every read is an
independent uniform field, is the law of `nativeRelease`, so of `release`.
With `BitProg.tapeLaw_run` this is the law of running it on a uniform bit tape.
The producer/finalizer gap (the exported tail and the skipped bits) is
`releaseTape_law`. -/

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler
open BitProg

/-! ### Read bounds (PRIVACY.md Lemma 5.6) -/

theorem BitProg.Reads.map {X Y : Type} (p : BitProg X) (f : X → Y) (L : Nat) (h : Reads p L) :
    Reads (p.map f) L :=
  Reads.bind p _ L 0 h fun _ => trivial

theorem BitProg.Reads.ite {X : Type} {c : Prop} [Decidable c] {a b : BitProg X} {L : Nat}
    (ha : Reads a L) (hb : Reads b L) : Reads (if c then a else b) L := by
  split
  · exact ha
  · exact hb

theorem BitProg.Reads.read_iff {X : Type} (w : Nat) (k : Nat → BitProg X) (L : Nat) :
    Reads (read w k) L ↔ w ≤ L ∧ ∀ v < 2^w, Reads (k v) (L - w) := Iff.rfl

theorem onesRun_reads : ∀ m, Reads (onesRun m) m
  | 0 => trivial
  | m+1 => (Reads.read_iff _ _ _).2 ⟨by omega, fun v _ => Reads.ite
      (Reads.map _ _ _ (by simpa using onesRun_reads m)) trivial⟩

theorem compareProg_reads (L E : Nat) : ∀ m p, L - p = m → Reads (compareProg L E p) (L - p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hm
  rw [compareProg]
  by_cases hpl : p < L
  · rw [ite_eq_left hpl]
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun b _ => Reads.ite trivial (Reads.ite trivial ?_)⟩
    have := ih (L - (p + min 8 (L - p))) (by omega) (p + min 8 (L - p)) rfl
    rwa [show L - (p + min 8 (L - p)) = L - p - min 8 (L - p) by omega] at this
  · rw [ite_eq_right hpl]
    trivial

/-- `n ≤ 2k+1` on cells `J < 2^60`. -/
theorem threshold_fst_le (k J : Nat) (hJ : J < 2^60) : (threshold k J).1 ≤ 2 * k + 1 := by
  unfold threshold exponent
  simp only
  have hm : J + 1 ≤ 2^60 := hJ
  have h1 : 2 * k * (J + 1) * 2^60 ≤ 2 * k * 2^120 := by
    rw [show (2:ℕ)^120 = 2^60 * 2^60 by norm_num, ← mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm)
  have h2 : (J + 1) * (J + 1) ≤ 2^120 := by
    rw [show (2:ℕ)^120 = 2^60 * 2^60 by norm_num]
    exact Nat.mul_le_mul hm hm
  have h3 : (2 * k * (J + 1) * 2^60 + (J + 1) * (J + 1) + 2^72 - 1) / 2^72 < (2 * k + 2) * 2^48 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity)]
    have : (2 * k + 2) * 2^48 * 2^72 = 2 * k * 2^120 + 2 * 2^120 := by ring
    rw [this]
    have : (2:ℕ)^72 < 2^120 := by norm_num
    omega
  have h4 := (Nat.div_lt_iff_lt_mul (show 0 < 2^48 by positivity)).2 h3
  omega

theorem acceptProg_reads (k : Nat) : Reads (acceptProg k) (2 * k + 124) := by
  by_cases hk : k < 4
  · rw [acceptProg_of_lt4 k hk]
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun w _ => Reads.ite trivial (Reads.ite trivial ?_)⟩
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun b _ => Reads.ite trivial (Reads.ite trivial ?_)⟩
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun lo hlo =>
      Reads.ite trivial (Reads.ite trivial (Reads.map _ _ _ ?_))⟩
    have hJ : w % 2^8 * 2^52 + lo < 2^60 := by
      have := Nat.mod_lt w (show 0 < 2^8 by positivity)
      have : w % 2^8 * 2^52 + lo < (w % 2^8 + 1) * 2^52 := by
        rw [Nat.add_mul, one_mul]; omega
      calc _ < (w % 2^8 + 1) * 2^52 := this
        _ ≤ 2^8 * 2^52 := Nat.mul_le_mul_right _ (by omega)
        _ = 2^60 := by norm_num
    have hn := threshold_fst_le k _ hJ
    exact Reads.mono _ _ _ (compareProg_reads _ _ _ 16 rfl) (by omega)
  · rw [acceptProg_of_ge4 k hk]
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun u8 hu8 => (Reads.read_iff _ _ _).2
      ⟨by omega, fun lo hlo => Reads.map _ _ _ ?_⟩⟩
    have hJ : u8 * 2^52 + lo < 2^60 := by
      have : u8 * 2^52 + lo < (u8 + 1) * 2^52 := by rw [Nat.add_mul, one_mul]; omega
      calc _ < (u8 + 1) * 2^52 := this
        _ ≤ 2^8 * 2^52 := Nat.mul_le_mul_right _ (by omega)
        _ = 2^60 := by norm_num
    have hn := threshold_fst_le k _ hJ
    exact Reads.mono _ _ _ (compareProg_reads _ _ _ 0 rfl) (by omega)

theorem nativeShell_le (g k : Nat) (h : nativeShell g = some k) : k ≤ K := by
  unfold nativeShell at h
  simp only at h
  have hK : 2 ≤ K := by unfold K; norm_num
  split_ifs at h with h1 h2 h3 h4
  · cases h; omega
  · cases h; omega
  · cases h; exact h4.2.2

theorem proposalProg_reads : Reads proposalProg proposalBits := by
  unfold proposalProg
  refine Reads.mono _ _ _ (Reads.bind _ _ shellRunLimit (2 * K + 124) (onesRun_reads _)
    fun g => ?_) (le_of_eq (by unfold proposalBits shellRunLimit; ring))
  unfold shellAccept
  cases hg : nativeShell g with
  | none => trivial
  | some k =>
    simp only
    exact Reads.map _ _ _ (Reads.mono _ _ _ (acceptProg_reads k)
      (by have := nativeShell_le g k hg; omega))

theorem attemptsProg_reads (n : Nat) : Reads (attemptsProg proposalProg n) (n * proposalBits) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Reads.mono _ _ _ (Reads.bind _ _ proposalBits (n * proposalBits) proposalProg_reads
      fun o => ?_) (le_of_eq (by ring))
    rcases o with _ | x
    · exact ih
    · trivial

/-- The refinement loop reads at most `44 - d` bits: it resolves by depth
    `gridBits = 42` (`resolveIndex_deep`). -/
theorem refineProg_reads (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) (C : ℤ) (k : Nat)
    (neg : Bool) : ∀ m d P, 60 - d = m → d % 4 = 0 →
    Reads (refineProg R t C k neg P d) (44 - d) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d P hm h4
  have hsd : startDepth t ≤ 44 := min_le_right _ _
  rw [refineProg]
  by_cases hs : d < startDepth t
  · rw [ite_eq_left hs]
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun v _ => ?_⟩
    have := ih (60 - (d + 4)) (by omega) (d + 4) (P * 2^4 + v) rfl (by omega)
    rwa [show 44 - (d + 4) = 44 - d - 4 by omega] at this
  rw [ite_eq_right hs]
  cases hres : resolveIndex R t C k P d neg with
  | some i => trivial
  | none =>
    have hd : d < gridBits := by
      by_contra h
      have := resolveIndex_deep R t hR ht C k P d (by omega) neg
      rw [hres] at this
      exact absurd this (by simp)
    have hg : gridBits = 42 := rfl
    have hd60 : d < 60 := by omega
    simp only
    rw [ite_eq_left hd60]
    refine (Reads.read_iff _ _ _).2 ⟨by omega, fun v _ => ?_⟩
    have := ih (60 - (d + 4)) (by omega) (d + 4) (P * 2^4 + v) rfl (by omega)
    rwa [show 44 - (d + 4) = 44 - d - 4 by omega] at this

/-! ### The whole coordinate -/

/-- `finalize_normalized` after the producer: the coin (`coin(e)`,
    `draw_bits(e, 1) != 0` is negative), then the refinement loop; `R = 0`
    reads nothing. -/
def finalizeProg {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ) :
    Option (Nat × Nat × Nat) → BitProg (Option Out)
  | none => done none
  | some (k, P, d) => if R = 0 then done (some (ψ 0)) else read 1 fun c =>
      (refineProg R t C k (decide (c ≠ 0)) P d).map fun i => some (ψ i)

/-- The native program for one coordinate: the producer (`proposal_step` under
    the failure budget), then `finalize_normalized` (`finalizeProg`). -/
def releaseProg {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ) : BitProg (Option Out) :=
  (attemptsProg proposalProg M).bind (finalizeProg ψ R t C)

/-- The finalizer reads at most 37 bits: the coin and nine nibbles from depth 8. -/
theorem finalizeProg_reads {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (C : ℤ) (x : Option (Nat × Nat × Nat)) (hx : GoodDepth x) : Reads (finalizeProg ψ R t C x) 37 := by
  rcases x with _ | ⟨k, P, d⟩
  · trivial
  · refine Reads.ite trivial ((Reads.read_iff _ _ _).2 ⟨by omega, fun c _ => Reads.map _ _ _ ?_⟩)
    rcases hx with rfl | rfl
    · exact refineProg_reads R t hR ht C k _ _ 8 P rfl rfl
    · exact Reads.mono _ _ _ (refineProg_reads R t hR ht C k _ _ 60 P rfl rfl) (by omega)

theorem outIndex_zero (t : Nat) (N : ℤ) : outIndex 0 t N = 0 := by
  unfold outIndex rnEven
  simp

theorem eager_coin {Y : Type} (f : Bool → Y) :
    (eager (read 1 fun c => done (f (decide (c ≠ 0))))).law =
      (Sampler.map (fun s => f (!s)) lazyFair).law := by
  classical
  funext y
  rw [eager_read_law, law_map_apply, tsum_fintype, Fintype.sum_bool, lazyFair_law, lazyFair_law]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, eager, law_pure]
  simp only [ne_eq, not_true_eq_false, decide_false, one_ne_zero, not_false_eq_true, decide_true,
    Bool.not_true, Bool.not_false, one_div]

theorem eager_map_congr {X Y : Type} (p q : BitProg X) (f : X → Y)
    (h : (eager p).law = (eager q).law) : (eager (p.map f)).law = (eager (q.map f)).law := by
  rw [eager_map_law, eager_map_law]
  exact law_bind_congr _ _ _ _ h fun _ => rfl

/-- The coin and the refinement loop, against the full-width finalizer after
    the low bits of `J`. -/
theorem finalizeProg_law {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ) (k P d : Nat)
    (hd : d = 8 ∨ d = 60) :
    (eager (read 1 fun c => (refineProg R t C k (decide (c ≠ 0)) P d).map fun i => some (ψ i))).law =
      (eager ((restOf (some (k, P, d))).bind fun
        | none => done none
        | some x => read 1 fun c => done (some (ψ (lazyIndex R t C x.1.1 x.1.2 (decide (c ≠ 0))
            (packedDepth x.2)).1)))).law := by
  have hpd : packedDepth (decide (d = 8)) = d := by
    rcases hd with rfl | rfl <;> rfl
  calc (eager (read 1 fun c => (refineProg R t C k (decide (c ≠ 0)) P d).map fun i => some (ψ i))).law
      = (eager (read 1 fun c => read (60 - d) fun r =>
          done (some (ψ (lazyIndex R t C k (P * 2^(60 - d) + r) (decide (c ≠ 0)) d).1)))).law := by
        apply eager_read_congr
        intro c _
        rw [eager_map_congr _ _ _ (refineProg_law R t C k _ _ d P rfl (by omega) (by omega))]
        rfl
    _ = (eager (read (60 - d) fun r => read 1 fun c =>
          done (some (ψ (lazyIndex R t C k (P * 2^(60 - d) + r) (decide (c ≠ 0)) d).1)))).law :=
        eager_read_swap _ _ _
    _ = _ := by
        rw [restOf, restProg, bind_read]
        apply eager_read_congr
        intro r _
        rw [done_bind]
        simp only [hpd]

/-- **The native program has the law of `nativeRelease`**, hence of `release`
    (`nativeRelease_law`). -/
theorem eager_releaseProg {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (C : ℤ) : (eager (releaseProg ψ R t C)).law = (nativeRelease ψ R t C).law := by
  let G : Option ((Nat × Nat) × Bool) → BitProg (Option Out) := fun
    | none => done none
    | some x => read 1 fun c => done (some (ψ (lazyIndex R t C x.1.1 x.1.2 (decide (c ≠ 0))
        (packedDepth x.2)).1))
  calc (eager (releaseProg ψ R t C)).law
      = (eager ((attemptsProg proposalProg M).bind fun o => (restOf o).bind G)).law := by
        unfold releaseProg
        apply eager_bind_congr_on _ GoodDepth _ _ (attemptsProg_outputs M)
        rintro (_ | ⟨k, P, d⟩) hd
        · rfl
        · show (eager (if R = 0 then _ else _)).law = _
          by_cases h0 : R = 0
          · rw [ite_eq_left h0, restOf, restProg, bind_read]
            refine (eager_read_drop _ _ _ fun r _ => ?_).symm
            rw [done_bind]
            refine eager_read_drop _ _ _ fun c _ => ?_
            rw [lazyIndex_spec R t hR ht C _ _ _ _ (by unfold packedDepth; split <;> omega), h0,
              outIndex_zero]
          · rw [ite_eq_right h0]
            exact finalizeProg_law ψ R t C k P d hd
    _ = (eager ((attemptsProg (proposalProg.bind restOf) M).bind G)).law := by
        rw [← attemptsProg_restOf, bind_assoc]
    _ = ((nativeAttempts M).bind fun o => eager (G o)).law := by
        rw [eager_bind_law]
        exact law_bind_congr _ _ _ _ (attemptsProg_law M) fun _ => rfl
    _ = (nativeRelease ψ R t C).law := by
        unfold nativeRelease nativeSigned
        rw [law_map_bind]
        apply law_bind_congr _ _ _ _ rfl
        rintro (_ | x)
        · show (Sampler.pure none).law = (Sampler.map _ (Sampler.pure none)).law
          rw [law_map_pure]
          rfl
        · rw [law_map_map]
          exact eager_coin fun s => some (ψ (lazyIndex R t C x.1.1 x.1.2 s (packedDepth x.2)).1)

/-- `releaseProg` has the law of the reference release. -/
theorem releaseProg_law {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (C : ℤ) : (eager (releaseProg ψ R t C)).law = release (fun N => ψ (outIndex R t N)) C := by
  rw [eager_releaseProg ψ R t hR ht, nativeRelease_law ψ R t hR ht C]

/-! ### Read widths -/

theorem onesRun_widths : ∀ m, Widths (onesRun m)
  | 0 => trivial
  | m+1 => (Widths.read_iff _ _).2 ⟨le_rfl, by omega, fun _ =>
      Widths.ite (Widths.map _ _ (onesRun_widths m)) trivial⟩

theorem compareProg_widths (L E : Nat) : ∀ m p, L - p = m → Widths (compareProg L E p) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p hm
  rw [compareProg]
  by_cases hpl : p < L
  · rw [ite_eq_left hpl]
    exact (Widths.read_iff _ _).2 ⟨by omega, by omega, fun _ => Widths.ite trivial
      (Widths.ite trivial (ih _ (by omega) _ rfl))⟩
  · rw [ite_eq_right hpl]
    trivial

theorem acceptProg_widths (k : Nat) : Widths (acceptProg k) := by
  have hc (L E p P : Nat) : Widths ((compareProg L E p).map fun a =>
      if a then some (P, 60) else none) := Widths.map _ _ (compareProg_widths _ _ _ _ rfl)
  by_cases hk : k < 4
  · rw [acceptProg_of_lt4 k hk]
    refine (Widths.read_iff _ _).2 ⟨by omega, by omega, fun w => Widths.ite trivial
      (Widths.ite trivial ?_)⟩
    refine (Widths.read_iff _ _).2 ⟨by omega, by omega, fun b => Widths.ite trivial
      (Widths.ite trivial ?_)⟩
    exact (Widths.read_iff _ _).2 ⟨by omega, by omega, fun lo => Widths.ite trivial
      (Widths.ite trivial (hc _ _ _ _))⟩
  · rw [acceptProg_of_ge4 k hk]
    exact (Widths.read_iff _ _).2 ⟨by omega, by omega, fun u8 =>
      (Widths.read_iff _ _).2 ⟨by omega, by omega, fun lo => hc _ _ _ _⟩⟩

theorem proposalProg_widths : Widths proposalProg := by
  refine Widths.bind _ _ (onesRun_widths _) fun g => ?_
  unfold shellAccept
  cases nativeShell g with
  | none => trivial
  | some k => exact Widths.map _ _ (acceptProg_widths k)

theorem attemptsProg_widths (n : Nat) : Widths (attemptsProg proposalProg n) := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Widths.bind _ _ proposalProg_widths fun o => ?_
    rcases o with _ | x
    · exact ih
    · trivial

theorem refineProg_widths (R : ℤ) (t : Nat) (C : ℤ) (k : Nat) (neg : Bool) :
    ∀ m d P, 60 - d = m → Widths (refineProg R t C k neg P d) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d P hm
  have hsd : startDepth t ≤ 44 := min_le_right _ _
  rw [refineProg]
  by_cases hs : d < startDepth t
  · rw [ite_eq_left hs]
    exact (Widths.read_iff _ _).2 ⟨by omega, by omega, fun v => ih _ (by omega) _ _ rfl⟩
  rw [ite_eq_right hs]
  cases resolveIndex R t C k P d neg with
  | some i => trivial
  | none =>
    simp only
    by_cases hd : d < 60
    · rw [ite_eq_left hd]
      exact (Widths.read_iff _ _).2 ⟨by omega, by omega, fun v => ih _ (by omega) _ _ rfl⟩
    · rw [ite_eq_right hd]
      trivial

theorem finalizeProg_widths {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ)
    (x : Option (Nat × Nat × Nat)) : Widths (finalizeProg ψ R t C x) := by
  rcases x with _ | ⟨k, P, d⟩
  · trivial
  · exact Widths.ite trivial ((Widths.read_iff _ _).2 ⟨le_rfl, by omega, fun c =>
      Widths.map _ _ (refineProg_widths R t C k _ _ d P rfl)⟩)

/-- Accepted shells are at most `K_MAX`. -/
def GoodShell : Option (Nat × Nat × Nat) → Prop
  | none => True
  | some (k, _, _) => k ≤ K

theorem attemptsProg_shell (n : Nat) : Outputs (attemptsProg proposalProg n) GoodShell := by
  have hstep : Outputs proposalProg GoodShell := by
    unfold proposalProg
    refine Outputs.bind _ _ (fun _ => True) _ (Outputs.true _) fun g _ => ?_
    unfold shellAccept
    cases hg : nativeShell g with
    | none => trivial
    | some k =>
      exact Outputs.map_of _ _ _ fun o => by
        rcases o with _ | ⟨P, d⟩
        · trivial
        · exact nativeShell_le g k hg
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Outputs.bind _ _ GoodShell _ hstep fun o ho => ?_
    rcases o with _ | x
    · exact ih
    · exact ho

/-- The producer reads at least one bit (the first bit of the shell run). -/
theorem attemptsProg_reads_one (t : Nat → Fin 2) : 1 ≤ (run (attemptsProg proposalProg M) t).2 := by
  rw [show M = 63 + 1 from rfl, attemptsProg, proposalProg,
    show shellRunLimit = K * K + 1 from rfl, onesRun, bind_read, bind_read]
  simp only [BitProg.run]
  omega

/-! ### On the uniform tape, with the producer's tail export -/

/-- Words the producer has moved into `e.bits` after drawing `n` bits
    (`preload_first` loads the first). -/
def wordsServed (n : Nat) : Nat := max 1 ((n + 63) / 64)

/-- `entropy_export_tail64`: `e.available` bits, then the cached word if any, at
    most 64. -/
def tailCarry (n : Nat) : Nat :=
  min (64 * wordsServed n - n + (if wordsServed n % 2 = 1 then 64 else 0)) 64

/-- `next_counter`: the first 128-bit unit the producer has not used. -/
def tailCounter (n : Nat) : Nat := (wordsServed n + 1) / 2

/-- The bits the finalizer never sees: after the carried bits, it resumes at unit
    `tailCounter n`, bit `128 · tailCounter n` of the stream. -/
def tailSkip (n : Nat) : Nat := 128 * tailCounter n - n - tailCarry n

theorem tail_bounds (n : Nat) :
    n + tailCarry n ≤ 128 * tailCounter n ∧ 128 * tailCounter n ≤ n + 192 := by
  unfold tailCarry tailCounter wordsServed
  split_ifs <;> omega

/-- One coordinate on a bit stream: the producer reads from the start; the
    finalizer reads the carried tail, then the stream from unit `tailCounter`. -/
def releaseTape {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ) (tape : Nat → Fin 2) :
    Option Out :=
  let r := BitProg.run (attemptsProg proposalProg M) tape
  (BitProg.run (finalizeProg ψ R t C r.1)
    (gapTape (tailCarry r.2) (tailSkip r.2) (BitProg.shift tape r.2))).1

/-- **The native coordinate on a uniform stream of `128 N` bits** (the entropy
    budget of one logical sample, `N = entropyUnits`) has the law of `release`:
    the producer's adaptive reads, the bits it leaves unread, the exported tail
    and the skipped remainder of its last unit, and the finalizer's reads all
    fit, and the finalizer sees fresh uniform bits. -/
theorem releaseTape_law {Out : Type} (ψ : ℤ → Out) (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t)
    (C : ℤ) : tapeLaw (128 * entropyUnits) (releaseTape ψ R t C) =
      release (fun N => ψ (outIndex R t N)) C := by
  have hres := resource_ok
  have hN : 3 ≤ entropyUnits := by unfold entropyUnits; norm_num
  rw [← releaseProg_law ψ R t hR ht C]
  funext y
  have h := tapeLaw_run_cont (attemptsProg proposalProg M) GoodDepth (M * proposalBits)
    (128 * entropyUnits) (attemptsProg_outputs M) (attemptsProg_reads M) (by omega)
    (fun x n t' => (run (finalizeProg ψ R t C x) (gapTape (tailCarry n) (tailSkip n) t')).1)
    (fun x => (eager (finalizeProg ψ R t C x)).law) (fun x n hx hn => ?_) y
  · unfold releaseTape
    rw [h, releaseProg, eager_bind_law, law_bind]
  · obtain ⟨h1, h2⟩ := tail_bounds n
    generalize M * proposalBits = Lp at hres hn
    have hlen : 128 * entropyUnits - n = tailCarry n + tailSkip n +
        (128 * entropyUnits - 128 * tailCounter n) := by
      unfold tailSkip; omega
    rw [hlen, tapeLaw_gap _ _ _ (fun t' => (BitProg.run (finalizeProg ψ R t C x) t').1), tapeLaw_run]
    exact Reads.mono _ _ _ (finalizeProg_reads ψ R t hR ht C x hx) (by omega)

end OpenDPKernels
