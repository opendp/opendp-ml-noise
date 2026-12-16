module

public import OpenDPKernels.Implementation.BitTape
public import OpenDPKernels.Implementation.Native

@[expose] public section

/-! The native per-sample program as adaptive bit reads, in source order.

The programs here transcribe, read by read, what the native sampler draws for one
coordinate:

* `proposal_step` (`sampler.h`): the leading-ones run of `draw_ones_run`, one
  bit at a time, capped at `K²+1` (`onesRun`), the shell decision
  `nativeShell`, and `k2_accept_core` (`k2_acceptance.h`) with its exact field
  widths: for table shells a 16-bit draw whose low byte is the top byte of `J`
  and whose high byte is the top byte of `V`, an optional second byte of `V`,
  the low 52 bits of `J`, then `V` a byte at a time, most significant first,
  until `k2_compare_v` decides; for `k ≥ 4` the byte of `J`, its low 52 bits
  and `V` from the start. A shared budget of `M = 64` failed shells and
  rejections (`sample_k_binary_counted`, the `failed` counter);
* `finalize_normalized` (`normalized_lattice.h`): one coin (`1` is negative),
  then 4-bit refinements of `J` from the packed depth (8 after an early table
  accept, 60 otherwise) until `normalized_resolve` decides.

Each piece has the eager law of its `Native` counterpart. They are composed
into `releaseProg` in `OpenDPKernels.Implementation.ReleaseProgram`. -/

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler
open BitProg

/-! ### The capped leading-ones run -/

/-- `draw_ones_run` with room for `m` more ones: the number of leading ones,
    capped at `m` (at the cap it stops without reading the terminating bit). -/
def onesRun : Nat → BitProg Nat
  | 0 => done 0
  | m+1 => read 1 fun b => if b = 1 then (onesRun m).map Nat.succ else done 0

theorem onesRun_law : ∀ m : Nat,
    (eager (onesRun m)).law = (Sampler.map (fun g => min g m) geom).law
  | 0 => by
    funext y
    rw [law_map_apply]
    simp only [Nat.min_zero, onesRun, eager]
    rw [ENNReal.tsum_mul_right, show ∑' g, geom.law g = 1 from geom_normalized, one_mul,
      law_pure]
  | m+1 => by
    have ih := onesRun_law m
    have hs : (Sampler.map Nat.succ (eager (onesRun m))).law =
        (Sampler.map (fun g => (min g m).succ) geom).law := by
      unfold Sampler.map
      rw [law_bind_congr _ _ _ _ ih (fun _ => rfl)]
      exact law_map_map _ _ _
    funext y
    rw [onesRun, eager_read_law]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one]
    simp only [show ¬ (0 = 1) from by decide, ↓reduceIte, eager_map_law, hs]
    rw [eager, law_pure, law_map_apply, law_map_apply]
    conv_rhs => rw [tsum_eq_zero_add' CompleteLattice.summable]
    simp only [geom_law, Nat.zero_min, Nat.succ_min_succ, zero_add, pow_one]
    rw [← ENNReal.tsum_mul_left]
    simp only [eq_comm (a := y)]
    congr 1
    congr 1
    funext g
    rw [pow_succ]
    ring

/-! ### `k2_compare_v` -/

/-- The loop of `k2_compare_v` from bit `p` of the `L`-bit `V`: read up to a
    byte, most significant first, and compare with the same bits of `E`. -/
def compareProg (L E p : Nat) : BitProg Bool :=
  if p < L then
    read (min 8 (L - p)) fun b =>
      if b < chunkAt L E p (min 8 (L - p)) then done true
      else if chunkAt L E p (min 8 (L - p)) < b then done false
      else compareProg L E (p + min 8 (L - p))
  else done false
termination_by L - p

theorem chunkAt_cat (L p w s acc b r : Nat) (hb : b < 2^w) (hr : r < 2^s) (hs : L - p - w = s) :
    chunkAt L ((acc * 2^w + b) * 2^s + r) p w = b := by
  unfold chunkAt
  rw [hs, show (acc * 2^w + b) * 2^s + r = r + (acc * 2^w + b) * 2^s by ring,
    Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hr, zero_add,
    show acc * 2^w + b = b + 2^w * acc by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hb]

/-- Reading `V` lazily in `k2_compare_v` has the law of reading the rest of `V`
    at once and deciding with `compareFrom`. -/
theorem compareProg_bind {Z : Type} (L E : Nat) (κ : Bool → BitProg Z) :
    ∀ m p acc, L - p = m →
    (eager ((compareProg L E p).bind κ)).law =
      (eager (read (L - p) fun r => κ (compareFrom L (acc * 2^(L - p) + r) E p))).law := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro p acc hm
  by_cases hpl : p < L
  · rw [compareProg]
    simp only [hpl, ↓reduceIte]
    set w := min 8 (L - p) with hw
    set s := L - p - w with hs
    have hLp : L - p = w + s := by omega
    rw [hLp, eager_read_split]
    simp only [BitProg.bind]
    apply eager_read_congr
    intro b hb
    have hcf (r : Nat) (hr : r < 2^s) :
        compareFrom L (acc * 2^(w + s) + (b * 2^s + r)) E p =
          if b < chunkAt L E p w then true
          else if chunkAt L E p w < b then false
          else compareFrom L ((acc * 2^w + b) * 2^s + r) E (p + w) := by
      rw [show acc * 2^(w + s) + (b * 2^s + r) = (acc * 2^w + b) * 2^s + r by ring,
        compareFrom]
      simp only [hpl, ↓reduceIte, ← hw, chunkAt_cat L p w s acc b r hb hr hs.symm]
    by_cases h1 : b < chunkAt L E p w
    · simp only [h1, ↓reduceIte, BitProg.bind]
      refine (eager_read_drop _ _ _ fun r hr => ?_).symm
      rw [hcf r hr]
      simp only [h1, ↓reduceIte]
    · by_cases h2 : chunkAt L E p w < b
      · simp only [h1, h2, ↓reduceIte, BitProg.bind]
        refine (eager_read_drop _ _ _ fun r hr => ?_).symm
        rw [hcf r hr]
        simp only [h1, h2, ↓reduceIte]
      · simp only [h1, h2, ↓reduceIte]
        rw [ih s (by omega) (p + w) (acc * 2^w + b) (by omega),
          show L - (p + w) = s by omega]
        apply eager_read_congr
        intro r hr
        rw [hcf r hr]
        simp only [h1, h2, ↓reduceIte]
  · rw [compareProg]
    simp only [hpl, ↓reduceIte, BitProg.bind]
    refine (eager_read_drop _ _ _ fun r _ => ?_).symm
    rw [compareFrom]
    simp only [hpl, ↓reduceIte]

/-! ### `k2_accept_core` -/

/-- `k2_accept_core` for shell `k`, read by read: on acceptance the packed prefix
    of `J` and its depth (`packed_from_raw(u8, 2)` or `packed_from_raw(j, 15)`). -/
def acceptProg (k : Nat) : BitProg (Option (Nat × Nat)) :=
  if k < 4 then
    read 16 fun w =>
      if w / 2^8 < rowAccept k (w % 2^8) / 2^8 then done (some (w % 2^8, 8))
      else if (rowReject k (w % 2^8) - 1) / 2^8 < w / 2^8 then done none
      else read 8 fun b =>
        if w / 2^8 * 2^8 + b < rowAccept k (w % 2^8) then done (some (w % 2^8, 8))
        else if rowReject k (w % 2^8) - 1 < w / 2^8 * 2^8 + b then done none
        else read 52 fun lo =>
          let J := w % 2^8 * 2^52 + lo
          let L := (threshold k J).1 + 63
          let E := (threshold k J).2
          if w / 2^8 * 2^8 + b < E / 2^(L - 16) % 2^16 then done (some (J, 60))
          else if E / 2^(L - 16) % 2^16 < w / 2^8 * 2^8 + b then done none
          else (compareProg L E 16).map fun a => if a then some (J, 60) else none
  else
    read 8 fun u8 => read 52 fun lo =>
      let J := u8 * 2^52 + lo
      (compareProg ((threshold k J).1 + 63) (threshold k J).2 0).map
        fun a => if a then some (J, 60) else none

/-- The bits of `J` below the packed prefix, read after the fact: `J` and whether
    the accept was early. (In the native code the finalizer reads them.) -/
def restProg (k : Nat) : Option (Nat × Nat) → BitProg (Option ((Nat × Nat) × Bool))
  | none => done none
  | some (P, d) => read (60 - d) fun r => done (some ((k, P * 2^(60 - d) + r), decide (d = 8)))

/-- The full-width acceptance: `J`, then `V`, then the decision. -/
def acceptFull (k : Nat) : BitProg (Option ((Nat × Nat) × Bool)) :=
  read 60 fun J => read ((threshold k J).1 + 63) fun V =>
    done (if nativeDecision k J V then some ((k, J), earlyAccept k J V) else none)

theorem eager_read_split3 {X : Type} (c : Nat) (k : Nat → BitProg X) :
    (eager (read (c + 16) k)).law =
      (eager (read 8 fun a => read 8 fun b => read c fun r => k ((a * 2^8 + b) * 2^c + r))).law := by
  rw [show c + 16 = 8 + (8 + c) by omega, eager_read_split]
  apply eager_read_congr
  intro a _
  rw [eager_read_split]
  apply eager_read_congr
  intro b _
  apply eager_read_congr
  intro r _
  congr 3
  ring

/-- The table path's read order: the top bytes of `V` and `J`, the second byte
    of `V`, the low bits of `J`, then the rest of `V`. -/
theorem reorder {X : Type} (Lf : Nat → Nat) (D : Nat → Nat → X) :
    (eager (read 60 fun J => read (Lf J + 16) fun V => done (D J V))).law =
      (eager (read 8 fun vhi => read 8 fun u8 => read 8 fun b => read 52 fun lo =>
        read (Lf (u8 * 2^52 + lo)) fun vr =>
          done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))).law := by
  calc (eager (read 60 fun J => read (Lf J + 16) fun V => done (D J V))).law
      = (eager (read 8 fun u8 => read 52 fun lo =>
          read (Lf (u8 * 2^52 + lo) + 16) fun V => done (D (u8 * 2^52 + lo) V))).law :=
        eager_read_split 8 52 _
    _ = (eager (read 8 fun u8 => read 52 fun lo => read 8 fun vhi => read 8 fun b =>
          read (Lf (u8 * 2^52 + lo)) fun vr =>
            done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))).law := by
        apply eager_read_congr; intro u8 _
        apply eager_read_congr; intro lo _
        exact eager_read_split3 _ _
    _ = (eager (read 8 fun u8 => read 8 fun vhi => read 52 fun lo => read 8 fun b =>
          read (Lf (u8 * 2^52 + lo)) fun vr =>
            done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))).law := by
        apply eager_read_congr; intro u8 _
        exact eager_read_swap 52 8 (fun lo vhi => read 8 fun b =>
          read (Lf (u8 * 2^52 + lo)) fun vr =>
            done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))
    _ = (eager (read 8 fun u8 => read 8 fun vhi => read 8 fun b => read 52 fun lo =>
          read (Lf (u8 * 2^52 + lo)) fun vr =>
            done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))).law := by
        apply eager_read_congr; intro u8 _
        apply eager_read_congr; intro vhi _
        exact eager_read_swap 52 8 (fun lo b =>
          read (Lf (u8 * 2^52 + lo)) fun vr =>
            done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))
    _ = _ := eager_read_swap 8 8 (fun u8 vhi => read 8 fun b => read 52 fun lo =>
          read (Lf (u8 * 2^52 + lo)) fun vr =>
            done (D (u8 * 2^52 + lo) ((vhi * 2^8 + b) * 2^(Lf (u8 * 2^52 + lo)) + vr)))

theorem acceptProg_of_ge4 (k : Nat) (hk : ¬ k < 4) : acceptProg k =
    read 8 fun u8 => read 52 fun lo =>
      (compareProg ((threshold k (u8 * 2^52 + lo)).1 + 63) (threshold k (u8 * 2^52 + lo)).2 0).map
        fun a => if a then some (u8 * 2^52 + lo, 60) else none := by
  rw [acceptProg]
  split
  · contradiction
  · rfl

theorem div_cat (a b c : Nat) (hb : b < 2^c) : (a * 2^c + b) / 2^c = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hb, zero_add]

theorem mod_cat (a b c : Nat) (hb : b < 2^c) : (a * 2^c + b) % 2^c = b := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hb]

theorem restProg_late (k J : Nat) :
    (eager (restProg k (some (J, 60)))).law = (eager (done (some ((k, J), false)))).law := by
  rw [restProg]
  refine eager_read_drop _ _ _ fun r hr => ?_
  rw [Nat.sub_self, pow_zero, Nat.lt_one_iff] at hr
  subst hr
  simp

theorem acceptProg_ge4 (k : Nat) (hk : ¬ k < 4) :
    (eager ((acceptProg k).bind (restProg k))).law = (eager (acceptFull k)).law := by
  rw [acceptProg_of_ge4 k hk, acceptFull, bind_read, eager_read_split 8 52]
  apply eager_read_congr; intro u8 _
  rw [bind_read]
  apply eager_read_congr; intro lo _
  unfold BitProg.map
  rw [bind_assoc, compareProg_bind _ _ _ _ 0 0 rfl]
  apply eager_read_congr; intro V _
  have hd : nativeDecision k (u8 * 2^52 + lo) V = compareFrom ((threshold k (u8 * 2^52 + lo)).1 + 63) V
      (threshold k (u8 * 2^52 + lo)).2 0 := by
    rw [nativeDecision]
    split
    · contradiction
    · rfl
  have he : earlyAccept k (u8 * 2^52 + lo) V = false := by
    simp [earlyAccept, hk]
  rw [hd, he, Nat.sub_zero, zero_mul, zero_add]
  cases compareFrom ((threshold k (u8 * 2^52 + lo)).1 + 63) V (threshold k (u8 * 2^52 + lo)).2 0
  · rfl
  · exact restProg_late _ _

theorem acceptProg_of_lt4 (k : Nat) (hk : k < 4) : acceptProg k =
    read 16 fun w =>
      if w / 2^8 < rowAccept k (w % 2^8) / 2^8 then done (some (w % 2^8, 8))
      else if (rowReject k (w % 2^8) - 1) / 2^8 < w / 2^8 then done none
      else read 8 fun b =>
        if w / 2^8 * 2^8 + b < rowAccept k (w % 2^8) then done (some (w % 2^8, 8))
        else if rowReject k (w % 2^8) - 1 < w / 2^8 * 2^8 + b then done none
        else read 52 fun lo =>
          if w / 2^8 * 2^8 + b < (threshold k (w % 2^8 * 2^52 + lo)).2 /
              2^((threshold k (w % 2^8 * 2^52 + lo)).1 + 63 - 16) % 2^16 then
            done (some (w % 2^8 * 2^52 + lo, 60))
          else if (threshold k (w % 2^8 * 2^52 + lo)).2 /
              2^((threshold k (w % 2^8 * 2^52 + lo)).1 + 63 - 16) % 2^16 < w / 2^8 * 2^8 + b then
            done none
          else (compareProg ((threshold k (w % 2^8 * 2^52 + lo)).1 + 63)
              (threshold k (w % 2^8 * 2^52 + lo)).2 16).map
            fun a => if a then some (w % 2^8 * 2^52 + lo, 60) else none := by
  rw [acceptProg]
  split
  · rfl
  · contradiction

/-- The full-width decision on the table path, as the chain of tests
    `k2_accept_core` makes. -/
theorem decision_table (k u8 J vhi b vr : Nat) (hk : k < 4) (hJ52 : J / 2^52 = u8) (hb : b < 2^8)
    (hvr : vr < 2^((threshold k J).1 + 47)) :
    (if nativeDecision k J ((vhi * 2^8 + b) * 2^((threshold k J).1 + 47) + vr) then
      some ((k, J), earlyAccept k J ((vhi * 2^8 + b) * 2^((threshold k J).1 + 47) + vr))
    else none) =
    if vhi < rowAccept k u8 / 2^8 then some ((k, J), true)
    else if (rowReject k u8 - 1) / 2^8 < vhi then none
    else if vhi * 2^8 + b < rowAccept k u8 then some ((k, J), true)
    else if rowReject k u8 - 1 < vhi * 2^8 + b then none
    else if vhi * 2^8 + b < (threshold k J).2 / 2^((threshold k J).1 + 63 - 16) % 2^16 then
      some ((k, J), false)
    else if (threshold k J).2 / 2^((threshold k J).1 + 63 - 16) % 2^16 < vhi * 2^8 + b then none
    else if compareFrom ((threshold k J).1 + 63) ((vhi * 2^8 + b) * 2^((threshold k J).1 + 47) + vr)
        (threshold k J).2 16 then some ((k, J), false)
    else none := by
  have hE := threshold_lt k J
  have hd0 : nativeDecision k J = fun V => filterDecision ((threshold k J).1 + 63) V
      (threshold k J).2 (rowAccept k u8) (rowReject k u8 - 1) := by
    funext V
    rw [nativeDecision, hJ52]
    simp only [hk, ↓reduceIte]
  have he0 : earlyAccept k J = fun V =>
      (decide (V / 2^((threshold k J).1 + 63 - 8) < rowAccept k u8 / 2^8) ||
        (decide (¬ (rowReject k u8 - 1) / 2^8 < V / 2^((threshold k J).1 + 63 - 8)) &&
          decide (V / 2^((threshold k J).1 + 63 - 16) < rowAccept k u8))) := by
    funext V
    rw [earlyAccept, hJ52]
    simp [hk]
  rw [hd0, he0]
  clear hd0 he0
  revert hvr hE
  generalize (threshold k J).1 = n
  generalize (threshold k J).2 = E
  intro hvr hE
  have h16 : ((vhi * 2^8 + b) * 2^(n + 47) + vr) / 2^(n + 63 - 16) = vhi * 2^8 + b := by
    rw [show n + 63 - 16 = n + 47 by omega, div_cat _ _ _ hvr]
  have h8 : ((vhi * 2^8 + b) * 2^(n + 47) + vr) / 2^(n + 63 - 8) = vhi := by
    rw [show n + 63 - 8 = (n + 63 - 16) + 8 by omega, Nat.pow_add 2 (n + 63 - 16) 8,
      ← Nat.div_div_eq_div_mul, h16, div_cat _ _ _ hb]
  have hEm : E / 2^(n + 63 - 16) % 2^16 = E / 2^(n + 63 - 16) := by
    apply Nat.mod_eq_of_lt
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show 16 + (n + 63 - 16) = n + 63 by omega]
    exact hE
  rw [hEm]
  unfold filterDecision
  simp only [h8, h16]
  rw [show n + 63 - 16 = n + 47 by omega]
  simp only [show (2:ℕ)^8 = 256 from rfl]
  by_cases c1 : vhi < rowAccept k u8 / 256
  · simp [c1]
  by_cases c2 : (rowReject k u8 - 1) / 256 < vhi
  · simp [c1, c2]
  by_cases c3 : vhi * 256 + b < rowAccept k u8
  · simp [c1, c2, c3]
  by_cases c4 : rowReject k u8 - 1 < vhi * 256 + b
  · simp [c1, c2, c3, c4]
  by_cases c5 : vhi * 256 + b < E / 2^(n + 47)
  · simp [c1, c2, c3, c4, c5]
  by_cases c6 : E / 2^(n + 47) < vhi * 256 + b
  · simp [c1, c2, c3, c4, c5, c6]
  · simp [c1, c2, c3, c4, c5, c6]

theorem acceptProg_lt4 (k : Nat) (hk : k < 4) :
    (eager ((acceptProg k).bind (restProg k))).law = (eager (acceptFull k)).law := by
  have hfull : (eager (acceptFull k)).law = (eager (read 60 fun J =>
      read ((threshold k J).1 + 47 + 16) fun V =>
        done (if nativeDecision k J V then some ((k, J), earlyAccept k J V) else none))).law := by
    unfold acceptFull
    apply eager_read_congr; intro J _
    rw [show (threshold k J).1 + 63 = (threshold k J).1 + 47 + 16 by omega]
  rw [hfull, reorder (fun J => (threshold k J).1 + 47)
    (fun J V => if nativeDecision k J V then some ((k, J), earlyAccept k J V) else none),
    acceptProg_of_lt4 k hk, bind_read]
  refine Eq.trans (eager_read_split 8 8 _) ?_
  apply eager_read_congr; intro vhi _
  apply eager_read_congr; intro u8 hu8
  rw [div_cat _ _ _ hu8, mod_cat _ _ _ hu8]
  have hJ (lo : Nat) (hlo : lo < 2^52) : (u8 * 2^52 + lo) / 2^52 = u8 := div_cat _ _ _ hlo
  by_cases c1 : vhi < rowAccept k u8 / 2^8
  · rw [ite_eq_left c1, done_bind]
    refine (eager_read_drop _ _ _ fun b hb => ?_).symm
    rw [restProg]
    apply eager_read_congr; intro lo hlo
    refine eager_read_drop _ _ _ fun vr hvr => ?_
    rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_left c1]
    rfl
  rw [ite_eq_right c1]
  by_cases c2 : (rowReject k u8 - 1) / 2^8 < vhi
  · rw [ite_eq_left c2, done_bind, restProg]
    refine (eager_read_drop _ _ _ fun b hb => ?_).symm
    refine eager_read_drop _ _ _ fun lo hlo => ?_
    refine eager_read_drop _ _ _ fun vr hvr => ?_
    rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_right c1, ite_eq_left c2]
  rw [ite_eq_right c2, bind_read]
  apply eager_read_congr; intro b hb
  by_cases c3 : vhi * 2^8 + b < rowAccept k u8
  · rw [ite_eq_left c3, done_bind, restProg]
    apply eager_read_congr; intro lo hlo
    refine (eager_read_drop _ _ _ fun vr hvr => ?_).symm
    rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_right c1, ite_eq_right c2, ite_eq_left c3]
    rfl
  rw [ite_eq_right c3]
  by_cases c4 : rowReject k u8 - 1 < vhi * 2^8 + b
  · rw [ite_eq_left c4, done_bind, restProg]
    refine (eager_read_drop _ _ _ fun lo hlo => ?_).symm
    refine eager_read_drop _ _ _ fun vr hvr => ?_
    rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
      ite_eq_left c4]
  rw [ite_eq_right c4, bind_read]
  apply eager_read_congr; intro lo hlo
  by_cases c5 : vhi * 2^8 + b < (threshold k (u8 * 2^52 + lo)).2 /
      2^((threshold k (u8 * 2^52 + lo)).1 + 63 - 16) % 2^16
  · rw [ite_eq_left c5, done_bind, restProg_late]
    refine (eager_read_drop _ _ _ fun vr hvr => ?_).symm
    rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
      ite_eq_right c4, ite_eq_left c5]
  rw [ite_eq_right c5]
  by_cases c6 : (threshold k (u8 * 2^52 + lo)).2 /
      2^((threshold k (u8 * 2^52 + lo)).1 + 63 - 16) % 2^16 < vhi * 2^8 + b
  · rw [ite_eq_left c6, done_bind, restProg]
    refine (eager_read_drop _ _ _ fun vr hvr => ?_).symm
    rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
      ite_eq_right c4, ite_eq_right c5, ite_eq_left c6]
  rw [ite_eq_right c6]
  unfold BitProg.map
  rw [bind_assoc, compareProg_bind _ _ _ _ 16 (vhi * 2^8 + b) rfl,
    show (threshold k (u8 * 2^52 + lo)).1 + 63 - 16 = (threshold k (u8 * 2^52 + lo)).1 + 47
      by omega]
  apply eager_read_congr; intro vr hvr
  rw [decision_table k u8 _ vhi b vr hk (hJ lo hlo) hb hvr, ite_eq_right c1, ite_eq_right c2, ite_eq_right c3,
    ite_eq_right c4, ite_eq_right c5, ite_eq_right c6, done_bind]
  cases compareFrom ((threshold k (u8 * 2^52 + lo)).1 + 63)
    ((vhi * 2^8 + b) * 2^((threshold k (u8 * 2^52 + lo)).1 + 47) + vr)
    (threshold k (u8 * 2^52 + lo)).2 16
  · rfl
  · exact restProg_late _ _

theorem acceptProg_law (k : Nat) :
    (eager ((acceptProg k).bind (restProg k))).law = (eager (acceptFull k)).law := by
  by_cases hk : k < 4
  · exact acceptProg_lt4 k hk
  · exact acceptProg_ge4 k hk

theorem acceptFull_law (k : Nat) :
    (eager (acceptFull k)).law = ((uniformBelow (2^60) (Nat.two_pow_pos _)).bind fun J =>
      Sampler.map (Option.map fun e => ((k, J.val), e)) (nativeAccept k J.val)).law := by
  show ((uniformBelow (2^60) (Nat.two_pow_pos _)).bind fun J => eager (read _ fun V => done _)).law = _
  apply law_bind_congr _ _ _ _ rfl
  intro J
  rw [nativeAccept, law_map_map]
  show ((uniformBelow _ _).bind fun V => eager (done _)).law = _
  unfold Sampler.map
  apply law_bind_congr _ _ _ _ rfl
  intro V
  show (Sampler.pure _).law = (Sampler.pure _).law
  by_cases h : nativeDecision k J.val V.val <;> simp [h]

/-! ### One proposal and the shared failure budget -/

theorem nativeShell_min (g : Nat) : nativeShell (min g shellRunLimit) = nativeShell g := by
  unfold nativeShell
  by_cases hg : g < shellRunLimit
  · simp only [min_eq_left hg.le]
  · simp only [min_eq_right (not_lt.1 hg), min_self, lt_irrefl, hg, false_and]

/-- The shell decision and `k2_accept_core`: `(k, packed prefix, depth)`. -/
def shellAccept (g : Nat) : BitProg (Option (Nat × Nat × Nat)) :=
  match nativeShell g with
  | none => done none
  | some k => (acceptProg k).map (Option.map fun Pd => (k, Pd))

/-- One `proposal_step`. -/
def proposalProg : BitProg (Option (Nat × Nat × Nat)) :=
  (onesRun shellRunLimit).bind shellAccept

/-- `restProg` on a proposal result. -/
def restOf : Option (Nat × Nat × Nat) → BitProg (Option ((Nat × Nat) × Bool))
  | none => done none
  | some (k, Pd) => restProg k (some Pd)

theorem proposalProg_law : (eager (proposalProg.bind restOf)).law = nativeProposal.law := by
  unfold proposalProg nativeProposal
  rw [bind_assoc, eager_bind_law, law_bind_congr _ _ _ _ (onesRun_law _) (fun _ => rfl),
    law_bind_map, law_bind_map]
  apply law_bind_congr _ _ _ _ rfl
  intro g
  unfold shellAccept
  rw [nativeShell_min]
  cases nativeShell g with
  | none => rfl
  | some k =>
    simp only
    unfold BitProg.map
    rw [bind_assoc]
    have h : (acceptProg k).bind (fun o => (done (Option.map (fun Pd => (k, Pd)) o)).bind restOf) =
        (acceptProg k).bind (restProg k) := by
      congr 1
      funext o
      cases o <;> rfl
    rw [h, acceptProg_law, acceptFull_law]

/-- The shared budget of `sample_k_binary_counted` and `proposal_step`: at most
    `n` failed shells or rejections. -/
def attemptsProg {α : Type} (step : BitProg (Option α)) : Nat → BitProg (Option α)
  | 0 => done none
  | n+1 => step.bind fun
    | none => attemptsProg step n
    | some x => done (some x)

theorem attemptsProg_restOf (n : Nat) :
    (attemptsProg proposalProg n).bind restOf = attemptsProg (proposalProg.bind restOf) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold attemptsProg
    rw [bind_assoc, bind_assoc]
    congr 1
    funext o
    rcases o with _ | ⟨k, P, d⟩
    · exact ih
    · rfl

theorem attemptsProg_law (n : Nat) :
    (eager (attemptsProg (proposalProg.bind restOf) n)).law = (nativeAttempts n).law := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold attemptsProg nativeAttempts
    rw [eager_bind_law]
    apply law_bind_congr _ _ _ _ proposalProg_law
    rintro (_ | x)
    · exact ih
    · rfl

/-! ### `finalize_normalized` -/

/-- The refinement loop of `finalize_normalized` from prefix `P` of depth `d`:
    a nibble at a time to the start depth, then until `normalized_resolve`
    decides. (It always decides by depth `gridBits`, `resolveIndex_deep`; the
    `d < 60` guard only makes the recursion structural.) -/
def refineProg (R : ℤ) (t : Nat) (C : ℤ) (k : Nat) (neg : Bool) (P d : Nat) : BitProg ℤ :=
  if d < startDepth t then read 4 fun v => refineProg R t C k neg (P * 2^4 + v) (d + 4)
  else match resolveIndex R t C k P d neg with
    | some i => done i
    | none => if d < 60 then read 4 fun v => refineProg R t C k neg (P * 2^4 + v) (d + 4)
      else done 0
termination_by 60 - d
decreasing_by
  · have : startDepth t ≤ 44 := min_le_right _ _
    omega
  · omega

theorem refineProg_law (R : ℤ) (t : Nat) (C : ℤ) (k : Nat) (neg : Bool) :
    ∀ m d P, 60 - d = m → d ≤ 60 → d % 4 = 0 →
    (eager (refineProg R t C k neg P d)).law =
      (eager (read (60 - d) fun r => done (lazyIndex R t C k (P * 2^(60 - d) + r) neg d).1)).law := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro d P hm hd h4
  -- one refinement step, when `lazyIndex` also moves to `d + 4`
  have step (hd60 : d < 60)
      (hl : ∀ r < 2^(60 - d), lazyIndex R t C k (P * 2^(60 - d) + r) neg d =
        lazyIndex R t C k (P * 2^(60 - d) + r) neg (d + 4)) :
      (eager (read 4 fun v => refineProg R t C k neg (P * 2^4 + v) (d + 4))).law =
        (eager (read (60 - d) fun r =>
          done (lazyIndex R t C k (P * 2^(60 - d) + r) neg d).1)).law := by
    have hs : 60 - d = 4 + (60 - (d + 4)) := by omega
    have hR : (eager (read (60 - d) fun r =>
          done (lazyIndex R t C k (P * 2^(60 - d) + r) neg d).1)).law =
        (eager (read (60 - d) fun r =>
          done (lazyIndex R t C k (P * 2^(60 - d) + r) neg (d + 4)).1)).law :=
      eager_read_congr _ _ _ fun r hr => by rw [hl r hr]
    rw [hR, hs, eager_read_split]
    apply eager_read_congr
    intro v _
    rw [ih (60 - (d + 4)) (by omega) (d + 4) _ rfl (by omega) (by omega)]
    apply eager_read_congr
    intro r _
    rw [show P * 2^(4 + (60 - (d + 4))) + (v * 2^(60 - (d + 4)) + r) =
      (P * 2^4 + v) * 2^(60 - (d + 4)) + r by rw [pow_add]; ring]
  have hdiv (r : Nat) (hr : r < 2^(60 - d)) : (P * 2^(60 - d) + r) / 2^(60 - d) = P :=
    div_cat _ _ _ hr
  rw [refineProg]
  by_cases hs : d < startDepth t
  · have : startDepth t ≤ 44 := min_le_right _ _
    rw [ite_eq_left hs]
    exact step (by omega) fun r _ => by rw [lazyIndex, ite_eq_left hs]
  rw [ite_eq_right hs]
  cases hres : resolveIndex R t C k P d neg with
  | some i =>
    refine (eager_read_drop _ _ _ fun r hr => ?_).symm
    rw [lazyIndex, ite_eq_right hs, hdiv r hr, hres]
  | none =>
    by_cases hd60 : d < 60
    · rw [ite_eq_left hd60]
      refine step hd60 fun r hr => ?_
      rw [lazyIndex, ite_eq_right hs, hdiv r hr, hres]
      simp only [hd60, ↓reduceIte]
    · rw [ite_eq_right hd60]
      refine (eager_read_drop _ _ _ fun r hr => ?_).symm
      rw [lazyIndex, ite_eq_right hs, hdiv r hr, hres]
      simp only [hd60, ↓reduceIte]

/-- Accepted depths are 8 or 60. -/
def GoodDepth : Option (Nat × Nat × Nat) → Prop
  | none => True
  | some (_, _, d) => d = 8 ∨ d = 60

theorem acceptProg_outputs (k : Nat) :
    Outputs (acceptProg k) fun o => ∀ P d, o = some (P, d) → d = 8 ∨ d = 60 := by
  have hc (L E p : Nat) (P : Nat) : Outputs ((compareProg L E p).map fun a =>
      if a then some (P, 60) else none) fun o => ∀ P d, o = some (P, d) → d = 8 ∨ d = 60 :=
    Outputs.map_of _ _ _ fun a => by cases a <;> simp
  have h8 (P : Nat) : Outputs (done (some (P, 8)))
      fun o => ∀ P d, o = some (P, d) → d = 8 ∨ d = 60 := by
    intro P' d h
    cases h
    exact Or.inl rfl
  have h60 (P : Nat) : Outputs (done (some (P, 60)))
      fun o => ∀ P d, o = some (P, d) → d = 8 ∨ d = 60 := by
    intro P' d h
    cases h
    exact Or.inr rfl
  have hn : Outputs (done none) fun o : Option (Nat × Nat) =>
      ∀ P d, o = some (P, d) → d = 8 ∨ d = 60 := by
    intro P d h
    cases h
  by_cases hk : k < 4
  · rw [acceptProg_of_lt4 k hk]
    refine (Outputs.read_iff _ _ _).2 fun w => Outputs.ite (h8 _) (Outputs.ite hn ?_)
    refine (Outputs.read_iff _ _ _).2 fun b => Outputs.ite (h8 _) (Outputs.ite hn ?_)
    refine (Outputs.read_iff _ _ _).2 fun lo => Outputs.ite (h60 _) (Outputs.ite hn ?_)
    exact hc _ _ _ _
  · rw [acceptProg_of_ge4 k hk]
    refine (Outputs.read_iff _ _ _).2 fun u8 => (Outputs.read_iff _ _ _).2 fun lo => ?_
    exact hc _ _ _ _

theorem proposalProg_outputs : Outputs proposalProg GoodDepth := by
  unfold proposalProg
  refine Outputs.bind _ _ (fun _ => True) _ ?_ fun g _ => ?_
  · exact Outputs.true _
  unfold shellAccept
  cases nativeShell g with
  | none => trivial
  | some k =>
    simp only
    unfold BitProg.map
    refine Outputs.bind _ _ _ _ (acceptProg_outputs k) fun o ho => ?_
    rcases o with _ | ⟨P, d⟩
    · trivial
    · exact ho P d rfl

theorem attemptsProg_outputs (n : Nat) : Outputs (attemptsProg proposalProg n) GoodDepth := by
  induction n with
  | zero => trivial
  | succ n ih =>
    refine Outputs.bind _ _ GoodDepth _ proposalProg_outputs fun o ho => ?_
    rcases o with _ | x
    · exact ih
    · exact ho

end OpenDPKernels
