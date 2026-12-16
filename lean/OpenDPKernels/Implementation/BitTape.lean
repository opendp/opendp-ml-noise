module

public import OpenDPKernels.Implementation.SamplerLaw
public import OpenDP.Samplers.Uniform
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

/-! Finite uniform bit tapes and adaptive sequential reads (PRIVACY.md 7.3).

A `BitProg` reads `w`-bit fields from a bit stream and branches on them. It has
two semantics:

* `run`: deterministic execution on a bit tape `Nat → Fin 2`. A `w`-bit read
  returns the next `w` bits, least significant first (as `draw_bits` packs
  them), and the tape advances by `w`;
* `eager`: each read is an independent uniform draw on `[0, 2^w)`.

`tapeLaw_run_cont` is the adaptive-read theorem: if every path reads at most `L`
bits, running the program on a uniform tape of length `L` has the law of the
eager program, and the bits after the ones it read are still uniform and
independent of everything it read, so any continuation that uses only them
sees a fresh uniform tape. `tapeLaw_gap` adds that discarding a block of bits
(as the producer's tail export does) leaves the remaining bits uniform. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler

/-- A program of adaptive fixed-width reads. -/
inductive BitProg (X : Type) : Type where
  | done : X → BitProg X
  | read : (w : Nat) → (Nat → BitProg X) → BitProg X

namespace BitProg

variable {X Y Z : Type}

def bind : BitProg X → (X → BitProg Y) → BitProg Y
  | done x, f => f x
  | read w k, f => read w fun v => (k v).bind f

def map (g : X → Y) (p : BitProg X) : BitProg Y := p.bind fun x => done (g x)

/-- The value of the first `w` bits, least significant first. -/
def bitsAt (t : Nat → Fin 2) (w : Nat) : Nat := ∑ i ∈ Finset.range w, (t i : Nat) * 2^i

def shift (t : Nat → Fin 2) (n : Nat) : Nat → Fin 2 := fun i => t (n + i)

/-- Execution on a tape: the result and the number of bits read. -/
def run : BitProg X → (Nat → Fin 2) → X × Nat
  | done x, _ => (x, 0)
  | read w k, t =>
    let r := run (k (bitsAt t w)) (shift t w)
    (r.1, w + r.2)

/-- Independent uniform draws. -/
def eager : BitProg X → Sampler X
  | done x => Sampler.pure x
  | read w k => (uniformBelow (2^w) (Nat.two_pow_pos _)).bind fun v => eager (k v.val)

/-- Every path reads at most `L` bits. -/
def Reads : BitProg X → Nat → Prop
  | done _, _ => True
  | read w k, L => w ≤ L ∧ ∀ v < 2^w, Reads (k v) (L - w)

theorem Reads.mono : ∀ (p : BitProg X) (L L' : Nat), Reads p L → L ≤ L' → Reads p L'
  | done _, _, _, _, _ => trivial
  | read w k, L, L', ⟨hw, hk⟩, h => ⟨by omega, fun v hv => Reads.mono (k v) _ _ (hk v hv) (by omega)⟩

theorem Reads.bind : ∀ (p : BitProg X) (f : X → BitProg Y) (a b : Nat), Reads p a →
    (∀ x, Reads (f x) b) → Reads (p.bind f) (a + b)
  | done x, f, a, b, _, hf => Reads.mono _ _ _ (hf x) (by omega)
  | read w k, f, a, b, ⟨hw, hk⟩, hf => ⟨by omega, fun v hv => by
      have := Reads.bind (k v) f _ _ (hk v hv) hf
      rwa [show a - w + b = a + b - w by omega] at this⟩

theorem shift_shift (t : Nat → Fin 2) (a b : Nat) : shift (shift t a) b = shift t (a + b) := by
  funext i; simp [shift, Nat.add_assoc]

theorem shift_zero (t : Nat → Fin 2) : shift t 0 = t := by funext i; simp [shift]

theorem run_bind : ∀ (p : BitProg X) (f : X → BitProg Y) (t : Nat → Fin 2),
    run (p.bind f) t =
      ((run (f (run p t).1) (shift t (run p t).2)).1,
        (run p t).2 + (run (f (run p t).1) (shift t (run p t).2)).2)
  | done x, f, t => by simp [bind, run, shift_zero]
  | read w k, f, t => by
    simp only [bind, run]
    rw [run_bind (k _) f, shift_shift]
    simp [Nat.add_assoc]

theorem eager_bind_law : ∀ (p : BitProg X) (f : X → BitProg Y),
    (eager (p.bind f)).law = ((eager p).bind fun x => eager (f x)).law
  | done x, f => by simp only [bind, eager]; exact (law_pure_bind x fun x => eager (f x)).symm
  | read w k, f => by
    simp only [bind, eager]
    rw [law_bind_assoc]
    exact law_bind_congr _ _ _ _ rfl fun v => eager_bind_law (k v.val) f

/-! ### Program algebra and eager laws -/

theorem bind_assoc : ∀ (p : BitProg X) (f : X → BitProg Y) (g : Y → BitProg Z),
    (p.bind f).bind g = p.bind fun x => (f x).bind g
  | done _, _, _ => rfl
  | read w k, f, g => by
    simp only [bind]
    congr 1
    funext v
    exact bind_assoc (k v) f g

theorem bind_read {X Y : Type} (w : Nat) (k : Nat → BitProg X) (f : X → BitProg Y) :
    (read w k).bind f = read w fun v => (k v).bind f := rfl

theorem done_bind {X Y : Type} (x : X) (f : X → BitProg Y) : (done x).bind f = f x := rfl

theorem inv_pow_add (a b : Nat) :
    ((2 : ℝ≥0∞)^(a + b))⁻¹ = (2^a)⁻¹ * (2^b)⁻¹ := by
  rw [pow_add, ENNReal.mul_inv (Or.inl (by simp)) (Or.inl (by simp))]

theorem eager_read_law (w : Nat) (k : Nat → BitProg X) (y : X) :
    (eager (read w k)).law y =
      ∑ v ∈ Finset.range (2^w), (2^w : ℝ≥0∞)⁻¹ * (eager (k v)).law y := by
  simp only [eager]
  rw [law_bind, tsum_fintype,
    ← Fin.sum_univ_eq_sum_range (fun v => (2^w : ℝ≥0∞)⁻¹ * (eager (k v)).law y)]
  simp only [uniformBelow_law]
  push_cast
  rfl

theorem eager_read_congr (w : Nat) (k k' : Nat → BitProg X)
    (h : ∀ v < 2^w, (eager (k v)).law = (eager (k' v)).law) :
    (eager (read w k)).law = (eager (read w k')).law := by
  funext y
  rw [eager_read_law, eager_read_law]
  exact Finset.sum_congr rfl fun v hv => by rw [h v (Finset.mem_range.1 hv)]

/-- A read whose value is not used does not change the law. -/
theorem eager_read_drop (w : Nat) (k : Nat → BitProg X) (μ : Law X)
    (h : ∀ v < 2^w, (eager (k v)).law = μ) : (eager (read w k)).law = μ := by
  funext y
  rw [eager_read_law, Finset.sum_congr rfl fun v hv => by rw [h v (Finset.mem_range.1 hv)],
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc]
  push_cast
  rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]

theorem sum_range_mul_split {M : Type} [AddCommMonoid M] (c B : Nat) (f : Nat → M) :
    ∑ x ∈ Finset.range (c * B), f x =
      ∑ u ∈ Finset.range c, ∑ v ∈ Finset.range B, f (u * B + v) := by
  induction c with
  | zero => simp
  | succ c ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

/-- An `a + b`-bit read is an `a`-bit read of the high part, then a `b`-bit read. -/
theorem eager_read_split (a b : Nat) (k : Nat → BitProg X) :
    (eager (read (a + b) k)).law =
      (eager (read a fun u => read b fun v => k (u * 2^b + v))).law := by
  funext y
  simp only [eager_read_law, Finset.mul_sum]
  rw [show 2^(a + b) = 2^a * 2^b from pow_add 2 a b, sum_range_mul_split, inv_pow_add]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

/-- Independent reads commute. -/
theorem eager_read_swap (a b : Nat) (k : Nat → Nat → BitProg X) :
    (eager (read a fun u => read b fun v => k u v)).law =
      (eager (read b fun v => read a fun u => k u v)).law := by
  funext y
  simp only [eager_read_law, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  ring

theorem eager_map_law (g : X → Y) (p : BitProg X) :
    (eager (p.map g)).law = (Sampler.map g (eager p)).law := by
  unfold BitProg.map Sampler.map
  rw [eager_bind_law]
  rfl

/-! ### Outputs -/

/-- Every result of `p` satisfies `S`. -/
def Outputs {X : Type} : BitProg X → (X → Prop) → Prop
  | BitProg.done x, S => S x
  | BitProg.read _ k, S => ∀ v, Outputs (k v) S

theorem Outputs.bind {X Y : Type} : ∀ (p : BitProg X) (f : X → BitProg Y) (S : X → Prop)
    (T : Y → Prop), Outputs p S → (∀ x, S x → Outputs (f x) T) → Outputs (p.bind f) T
  | BitProg.done x, _, _, _, hp, hf => hf x hp
  | BitProg.read _ k, f, S, T, hp, hf => fun v => Outputs.bind (k v) f S T (hp v) hf

theorem Outputs.map_of {X Y : Type} : ∀ (p : BitProg X) (f : X → Y) (T : Y → Prop),
    (∀ x, T (f x)) → Outputs (p.map f) T
  | BitProg.done x, _, _, h => h x
  | BitProg.read _ k, f, T, h => fun v => Outputs.map_of (k v) f T h

theorem Outputs.read_iff {X : Type} (w : Nat) (k : Nat → BitProg X) (S : X → Prop) :
    Outputs (read w k) S ↔ ∀ v, Outputs (k v) S := Iff.rfl

theorem Outputs.ite {X : Type} {c : Prop} [Decidable c] {a b : BitProg X} {S : X → Prop}
    (ha : Outputs a S) (hb : Outputs b S) : Outputs (if c then a else b) S := by
  split
  · exact ha
  · exact hb

theorem Outputs.true {X : Type} : ∀ p : BitProg X, Outputs p fun _ => True
  | BitProg.done _ => trivial
  | BitProg.read _ k => fun v => Outputs.true (k v)

theorem eager_bind_congr_on {X Y : Type} : ∀ (p : BitProg X) (S : X → Prop)
    (f f' : X → BitProg Y), Outputs p S →
    (∀ x, S x → (eager (f x)).law = (eager (f' x)).law) →
    (eager (p.bind f)).law = (eager (p.bind f')).law
  | BitProg.done x, _, _, _, hp, h => h x hp
  | BitProg.read _ k, S, f, f', hp, h => by
    rw [bind_read, bind_read]
    exact eager_read_congr _ _ _ fun v _ => eager_bind_congr_on (k v) S f f' (hp v) h

theorem bitsAt_lt (t : Nat → Fin 2) (w : Nat) : bitsAt t w < 2^w := by
  induction w with
  | zero => simp [bitsAt]
  | succ w ih =>
    rw [bitsAt, Finset.sum_range_succ, pow_succ]
    have : (t w : Nat) ≤ 1 := Nat.le_of_lt_succ (t w).isLt
    have h : ∑ i ∈ Finset.range w, (t i : Nat) * 2^i = bitsAt t w := rfl
    rw [h]
    nlinarith

/-- Every read is 1 to 64 bits wide (what `draw_bits` accepts). -/
def Widths {X : Type} : BitProg X → Prop
  | BitProg.done _ => True
  | BitProg.read w k => 1 ≤ w ∧ w ≤ 64 ∧ ∀ v, Widths (k v)

theorem Widths.read_iff {X : Type} (w : Nat) (k : Nat → BitProg X) :
    Widths (read w k) ↔ 1 ≤ w ∧ w ≤ 64 ∧ ∀ v, Widths (k v) := Iff.rfl

theorem Widths.bind {X Y : Type} : ∀ (p : BitProg X) (f : X → BitProg Y),
    Widths p → (∀ x, Widths (f x)) → Widths (p.bind f)
  | BitProg.done x, _, _, hf => hf x
  | BitProg.read _ k, f, ⟨h1, h2, hp⟩, hf => ⟨h1, h2, fun v => Widths.bind (k v) f (hp v) hf⟩

theorem Widths.map {X Y : Type} (p : BitProg X) (f : X → Y) (h : Widths p) : Widths (p.map f) :=
  Widths.bind p _ h fun _ => trivial

theorem Widths.ite {X : Type} {c : Prop} [Decidable c] {a b : BitProg X} (ha : Widths a)
    (hb : Widths b) : Widths (if c then a else b) := by
  split
  · exact ha
  · exact hb

theorem Reads.run_le {X : Type} : ∀ (p : BitProg X) (r : Nat) (t : Nat → Fin 2), Reads p r →
    (run p t).2 ≤ r
  | BitProg.done _, _, _, _ => Nat.zero_le _
  | BitProg.read w k, r, t, ⟨hw, hk⟩ => by
    have := Reads.run_le (k (bitsAt t w)) (r - w) (shift t w) (hk _ (bitsAt_lt t w))
    simp only [run]
    omega

theorem Outputs.run {X : Type} : ∀ (p : BitProg X) (S : X → Prop) (t : Nat → Fin 2), Outputs p S →
    S (BitProg.run p t).1
  | BitProg.done _, _, _, h => h
  | BitProg.read w k, S, t, h => Outputs.run (k (bitsAt t w)) S (shift t w) (h _)

/-! ### Uniform finite tapes -/

/-- A finite tape, padded with zeros. -/
def padTape {L : Nat} (t : Fin L → Fin 2) : Nat → Fin 2 := fun i => if h : i < L then t ⟨i, h⟩ else 0

/-- The law of `F` on a uniform tape of length `L`. -/
noncomputable def tapeLaw (L : Nat) (F : (Nat → Fin 2) → Y) : Law Y := fun y => by
  classical
  exact ∑ t : Fin L → Fin 2, if F (padTape t) = y then (2^L : ℝ≥0∞)⁻¹ else 0

theorem padTape_append_bits (w L : Nat) (a : Fin w → Fin 2) (b : Fin L → Fin 2) :
    bitsAt (padTape (Fin.append a b)) w = (finFunctionFinEquiv a).val := by
  rw [finFunctionFinEquiv_apply, bitsAt, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  have hi : (i : Nat) < w + L := by omega
  congr 1
  simp only [padTape, hi, ↓reduceDIte]
  rw [show (⟨i, hi⟩ : Fin (w + L)) = Fin.castAdd L i from rfl, Fin.append_left]

theorem padTape_append_shift (w L : Nat) (a : Fin w → Fin 2) (b : Fin L → Fin 2) :
    shift (padTape (Fin.append a b)) w = padTape b := by
  funext i
  unfold shift padTape
  by_cases h : i < L
  · have h' : w + i < w + L := by omega
    simp only [h', h, ↓reduceDIte]
    exact Fin.append_right a b ⟨i, h⟩
  · have h' : ¬ w + i < w + L := by omega
    simp only [h', h, ↓reduceDIte]

theorem sum_append {Y : Type} [AddCommMonoid Y] (w L : Nat) (g : (Fin (w + L) → Fin 2) → Y) :
    ∑ t, g t = ∑ a : Fin w → Fin 2, ∑ b : Fin L → Fin 2, g (Fin.append a b) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp (Fin.appendEquiv w L) g).symm

/-- **Adaptive sequential reads.** Running `p` on a uniform tape, then a
    continuation `F` on the unread bits, has the law of the eager program
    followed by the continuation's law `ν`, provided the continuation has law
    `ν x` on a uniform tape of the remaining length. -/
theorem tapeLaw_run_cont : ∀ (p : BitProg X) (S : X → Prop) (Lp L : Nat), Outputs p S →
    Reads p Lp → Lp ≤ L →
    ∀ (F : X → Nat → (Nat → Fin 2) → Y) (ν : X → Law Y),
    (∀ x n, S x → n ≤ Lp → tapeLaw (L - n) (F x n) = ν x) →
    ∀ y, tapeLaw L (fun t => F (run p t).1 (run p t).2 (shift t (run p t).2)) y =
      ∑' x, (eager p).law x * ν x y
  | done x, S, Lp, L, hS, _, _, F, ν, hF, y => by
    classical
    have h := congrFun (hF x 0 hS (Nat.zero_le _)) y
    simp only [Nat.sub_zero] at h
    simp only [run, shift_zero]
    rw [h, tsum_eq_single x]
    · simp [eager, law_pure]
    · intro x' hx; simp [eager, law_pure, hx]
  | read w k, S, Lp, L, hS, ⟨hw, hk⟩, hL, F, ν, hF, y => by
    classical
    obtain ⟨L', rfl⟩ : ∃ L', L = w + L' := ⟨L - w, by omega⟩
    have IH (a : Fin w → Fin 2) := tapeLaw_run_cont (k (finFunctionFinEquiv a).val) S (Lp - w) L'
      (hS _) (hk _ (finFunctionFinEquiv a).isLt) (by omega) (fun x n => F x (w + n)) ν
      (fun x n hx hn => by
        have := hF x (w + n) hx (by omega)
        rwa [show w + L' - (w + n) = L' - n by omega] at this) y
    unfold tapeLaw at IH ⊢
    rw [sum_append]
    simp only [run, ← shift_shift, padTape_append_bits, padTape_append_shift]
    have hsplit (a : Fin w → Fin 2) :
        (∑ b : Fin L' → Fin 2, if F (run (k (finFunctionFinEquiv a).val) (padTape b)).1
            (w + (run (k (finFunctionFinEquiv a).val) (padTape b)).2)
            (shift (padTape b) (run (k (finFunctionFinEquiv a).val) (padTape b)).2) = y
          then ((2:ℝ≥0∞)^(w + L'))⁻¹ else 0) =
        (2^w : ℝ≥0∞)⁻¹ * ∑' x, (eager (k (finFunctionFinEquiv a).val)).law x * ν x y := by
      rw [← IH a, Finset.mul_sum, inv_pow_add]
      apply Finset.sum_congr rfl
      intro b _
      split_ifs <;> simp
    simp only [hsplit]
    rw [← Equiv.sum_comp finFunctionFinEquiv.symm]
    simp only [Equiv.apply_symm_apply]
    simp only [eager, law_bind, uniformBelow_law]
    simp only [tsum_fintype, Finset.sum_mul, ← ENNReal.tsum_mul_left]
    rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
    apply Finset.sum_congr rfl
    intro a _
    apply tsum_congr
    intro x
    push_cast
    ring

/-- The eager law of a program is the law of running it on a uniform tape. -/
theorem tapeLaw_run (p : BitProg X) (L : Nat) (hp : Reads p L) :
    tapeLaw L (fun t => (run p t).1) = (eager p).law := by
  classical
  funext y
  have h := tapeLaw_run_cont p (fun _ => True) L L (Outputs.true p) hp le_rfl (fun x _ _ => x)
    (fun x z => if z = x then 1 else 0)
    (fun x n _ _ => by
      funext z
      unfold tapeLaw
      by_cases hz : x = z
      · subst hz
        simp only [ite_true]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        exact ENNReal.mul_inv_cancel (by simp) (by simp)
      · simp [hz, Ne.symm hz]) y
  rw [h, tsum_eq_single y]
  · simp
  · intro x hx; simp [Ne.symm hx]

/-! ### Discarded bits -/

/-- Keep the first `c` bits, then skip `g`. -/
def gapTape (c g : Nat) (t : Nat → Fin 2) : Nat → Fin 2 := fun i => if i < c then t i else t (i + g)

/-- Discarding `g` bits after the first `c` leaves a uniform tape. -/
theorem tapeLaw_gap (c g L : Nat) (G : (Nat → Fin 2) → Y) :
    tapeLaw (c + g + L) (fun t => G (gapTape c g t)) = tapeLaw (c + L) G := by
  classical
  funext y
  unfold tapeLaw
  rw [sum_append (c + g) L, sum_append c L]
  simp only [sum_append c g]
  have hg (a : Fin c → Fin 2) (m : Fin g → Fin 2) (b : Fin L → Fin 2) :
      gapTape c g (padTape (Fin.append (Fin.append a m) b)) = padTape (Fin.append a b) := by
    funext i
    unfold gapTape padTape
    by_cases hc : i < c
    · have h1 : i < c + g + L := by omega
      have h2 : i < c + L := by omega
      simp only [hc, h1, h2, ↓reduceIte, ↓reduceDIte]
      rw [show (⟨i, h1⟩ : Fin (c + g + L)) = Fin.castAdd L (Fin.castAdd g ⟨i, hc⟩) from rfl,
        Fin.append_left, Fin.append_left,
        show (⟨i, h2⟩ : Fin (c + L)) = Fin.castAdd L ⟨i, hc⟩ from rfl, Fin.append_left]
    · simp only [hc, ↓reduceIte]
      by_cases hl : i < c + L
      · have h1 : i + g < c + g + L := by omega
        simp only [h1, hl, ↓reduceDIte]
        rw [show (⟨i + g, h1⟩ : Fin (c + g + L)) = Fin.natAdd (c + g) ⟨i - c, by omega⟩ from
            Fin.ext (by simp; omega), Fin.append_right,
          show (⟨i, hl⟩ : Fin (c + L)) = Fin.natAdd c ⟨i - c, by omega⟩ from
            Fin.ext (by simp; omega), Fin.append_right]
      · have h1 : ¬ i + g < c + g + L := by omega
        simp only [h1, hl, ↓reduceDIte]
  simp only [hg]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  split_ifs
  · rw [show c + g + L = g + (c + L) by omega, inv_pow_add, ← mul_assoc]
    push_cast
    rw [ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
  · simp

end BitProg

end OpenDPKernels
