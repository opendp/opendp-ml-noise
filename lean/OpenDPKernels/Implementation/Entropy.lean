module

public import OpenDPKernels.Implementation.ReleaseProgram

@[expose] public section

/-! The entropy stream of `native/detail/entropy.h`, and the resources of one
coordinate (PRIVACY.md 7.4, Lemma 5.6).

`NativeEntropy` mirrors `NativeEntropy` and `drawU64`, `drawBits`, `drawOnesRun`,
`exportTail` and `resumeTail` mirror `draw_u64`, `draw_bits`,
`draw_ones_run`, `entropy_export_tail64` and `entropy_resume_from_tail`, on
natural numbers: every word is below `2^64`, so `x & (2^w - 1)`, `x >> w` and
`out | (c << written)` are `x % 2^w`, `x / 2^w` and `out + c * 2^written`.
The 128-bit unit `c` of a logical sample is `U c = (lo, hi)`; the stream
`streamOf U` lists its bits `lo` first, each word least significant bit first,
which is the order `draw_bits` serves them.

* `Inv τ m e`: the state `e` serves the bits of `τ` from position `m`.
  `drawBits_spec` and `runStream_spec`: drawing serves exactly the next bits, so
  running a `BitProg` with `drawBits` is `BitProg.run` on the stream, and the
  `ENTROPY_COUNTER_LIMIT` check never fails while the bits still to be read fit
  the remaining units (`Budget`);
* `drawOnesRun_spec`: the word-at-a-time leading-ones scan is `onesRun`;
* `export_resume`: the exported tail and the resumed stream are the carried
  bits and the stream from unit `tailCounter n`, the `gapTape` of
  `releaseTape_law`;
* `releaseStream_eq`: the producer and the finalizer run on the mirrored stream
  give `releaseTape`, and no counter check fails, from the certificate
  `resource_ok`. -/

namespace OpenDPKernels

open OpenDP

open BitProg

/-! ### Bits -/

/-- Bit `i` of `x`. -/
def bitOf (x i : Nat) : Fin 2 := ⟨x / 2^i % 2, Nat.mod_lt _ (by norm_num)⟩

/-- The stream of a logical sample: bit `i` is bit `i mod 64` of the low word of
    unit `i / 128` if `i mod 128 < 64`, else of its high word. -/
def streamOf (U : Nat → Nat × Nat) (i : Nat) : Fin 2 :=
  bitOf (if i % 128 < 64 then (U (i / 128)).1 else (U (i / 128)).2) (i % 64)

theorem bitsAt_congr (t t' : Nat → Fin 2) (w : Nat) (h : ∀ i < w, t i = t' i) :
    bitsAt t w = bitsAt t' w := by
  unfold bitsAt
  exact Finset.sum_congr rfl fun i hi => by rw [h i (Finset.mem_range.1 hi)]

theorem bitsAt_add (t : Nat → Fin 2) (a b : Nat) :
    bitsAt t (a + b) = bitsAt t a + 2^a * bitsAt (shift t a) b := by
  unfold bitsAt shift
  rw [Finset.sum_range_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_add]
  ring

theorem bitsAt_mod (t : Nat → Fin 2) (c a : Nat) (h : c ≤ a) :
    bitsAt t a % 2^c = bitsAt t c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitsAt_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (bitsAt_lt _ _)]

theorem bitsAt_div (t : Nat → Fin 2) (c a : Nat) (h : c ≤ a) :
    bitsAt t a / 2^c = bitsAt (shift t c) (a - c) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [bitsAt_add, Nat.add_mul_div_left _ _ (by positivity),
    Nat.div_eq_of_lt (bitsAt_lt _ _), zero_add, Nat.add_sub_cancel_left]

theorem bitsAt_bitOf (x w : Nat) : bitsAt (fun i => bitOf x i) w = x % 2^w := by
  induction w with
  | zero => simp [bitsAt, Nat.mod_one]
  | succ w ih =>
    rw [bitsAt_add, ih, Nat.mod_pow_succ]
    simp only [bitsAt, shift, bitOf, Finset.sum_range_one, pow_zero, mul_one, add_zero]

/-- The low word of unit `c`. -/
theorem stream_lo (U : Nat → Nat × Nat) (c : Nat) (hU : (U c).1 < 2^64) :
    bitsAt (shift (streamOf U) (128 * c)) 64 = (U c).1 := by
  rw [bitsAt_congr _ (fun i => bitOf (U c).1 i) 64 fun i hi => ?_, bitsAt_bitOf,
    Nat.mod_eq_of_lt hU]
  unfold shift streamOf
  have h1 : (128 * c + i) % 128 = i := by omega
  have h2 : (128 * c + i) / 128 = c := by omega
  have h3 : (128 * c + i) % 64 = i := by omega
  rw [h1, h2, h3, ite_eq_left hi]

/-- The high word of unit `c`. -/
theorem stream_hi (U : Nat → Nat × Nat) (c : Nat) (hU : (U c).2 < 2^64) :
    bitsAt (shift (streamOf U) (128 * c + 64)) 64 = (U c).2 := by
  rw [bitsAt_congr _ (fun i => bitOf (U c).2 i) 64 fun i hi => ?_, bitsAt_bitOf,
    Nat.mod_eq_of_lt hU]
  unfold shift streamOf
  have h1 : (128 * c + 64 + i) % 128 = 64 + i := by omega
  have h2 : (128 * c + 64 + i) / 128 = c := by omega
  have h3 : (128 * c + 64 + i) % 64 = i := by omega
  rw [h1, h2, h3, ite_eq_right (by omega)]

/-! ### `NativeEntropy` -/

/-- `NativeEntropy`, less the key and the logical sample (fixed in `U`). -/
structure NativeEntropy where
  counter : Nat
  cache : Nat
  hasCache : Bool
  bits : Nat
  avail : Nat
  failed : Bool

/-- Buffered bits after `avail`: the cached word. -/
def NativeEntropy.cacheBits (e : NativeEntropy) : Nat := if e.hasCache then 64 else 0

/-- `draw_u64`. -/
def drawU64 (U : Nat → Nat × Nat) (e : NativeEntropy) : Nat × NativeEntropy :=
  if e.failed then (0, e)
  else if e.hasCache then (e.cache, { e with hasCache := false })
  else if entropyUnits ≤ e.counter then (0, { e with failed := true })
  else ((U e.counter).1,
    { e with counter := e.counter + 1, cache := (U e.counter).2, hasCache := true })

/-- `if (e.available == 0) { e.bits = draw_u64(e); e.available = 64; }` -/
def refill (U : Nat → Nat × Nat) (e : NativeEntropy) : NativeEntropy :=
  if e.avail = 0 then { (drawU64 U e).2 with bits := (drawU64 U e).1, avail := 64 } else e

/-- The loop of `draw_bits`: `written` bits gathered in `out`. -/
def drawLoop (U : Nat → Nat × Nat) (count : Nat) : Nat → Nat → Nat → NativeEntropy → Nat × NativeEntropy
  | 0, _, out, e => (out, e)
  | fuel+1, written, out, e =>
    if written < count then
      let e1 := refill U e
      let take := min e1.avail (count - written)
      drawLoop U count fuel (written + take) (out + e1.bits % 2^take * 2^written)
        { e1 with bits := e1.bits / 2^take, avail := e1.avail - take }
    else (out, e)

/-- `draw_bits`. -/
def drawBits (U : Nat → Nat × Nat) (e : NativeEntropy) (count : Nat) : Nat × NativeEntropy :=
  if count = 0 then (0, e)
  else if 64 < count then (0, { e with failed := true })
  else if count < 64 ∧ count ≤ e.avail then
    (e.bits % 2^count, { e with bits := e.bits / 2^count, avail := e.avail - count })
  else drawLoop U count 3 0 0 e

/-- `e` serves the bits of `τ` from position `m`: `avail` buffered bits, then the
    cached word, then the units from `counter` on. -/
structure Inv (U : Nat → Nat × Nat) (τ : Nat → Fin 2) (m : Nat) (e : NativeEntropy) : Prop where
  avail_le : e.avail ≤ 64
  bits_eq : e.bits = bitsAt (shift τ m) e.avail
  cache_eq : e.hasCache = true → e.cache = bitsAt (shift τ (m + e.avail)) 64
  units : ∀ i, τ (m + e.avail + e.cacheBits + i) = streamOf U (128 * e.counter + i)
  ok : e.failed = false

/-- Units still to fetch for `r` more bits. -/
def NativeEntropy.need (e : NativeEntropy) (r : Nat) : Nat := (r - (e.avail + e.cacheBits) + 127) / 128

/-- The remaining reads fit below `ENTROPY_COUNTER_LIMIT`. -/
def Budget (e : NativeEntropy) (r : Nat) : Prop := e.counter + e.need r ≤ entropyUnits

/-- Units are 64-bit words. -/
def UnitsOk (U : Nat → Nat × Nat) : Prop := ∀ c, (U c).1 < 2^64 ∧ (U c).2 < 2^64

variable {U : Nat → Nat × Nat} {τ : Nat → Fin 2}

theorem refill_spec (hU : UnitsOk U) (m r : Nat) (e : NativeEntropy) (h : Inv U τ m e) (he : e.avail = 0)
    (hr : 1 ≤ r) (hb : Budget e r) :
    Inv U τ m (refill U e) ∧ (refill U e).avail = 64 ∧ Budget (refill U e) r ∧
      128 * e.counter + (refill U e).avail + (refill U e).cacheBits =
        128 * (refill U e).counter + e.avail + e.cacheBits := by
  have hok := h.ok
  have hu := h.units
  unfold refill drawU64
  simp only [he, ↓reduceIte, hok, Bool.false_eq_true]
  simp only [he, add_zero] at hu
  unfold Budget NativeEntropy.need at hb
  cases hc : e.hasCache
  · -- fetch unit `counter`
    simp only [NativeEntropy.cacheBits, hc, he, Bool.false_eq_true, ↓reduceIte, add_zero] at hu hb
    have hlim : ¬ entropyUnits ≤ e.counter := by omega
    simp only [Bool.false_eq_true, ↓reduceIte, hlim]
    refine ⟨⟨le_rfl, ?_, fun _ => ?_, fun i => ?_, rfl⟩, trivial, ?_, ?_⟩
    · rw [← stream_lo U e.counter (hU _).1]
      exact bitsAt_congr _ _ _ fun i _ => by simp only [shift]; exact (hu i).symm
    · rw [← stream_hi U e.counter (hU _).2]
      exact bitsAt_congr _ _ _ fun i _ => by
        simp only [shift]
        rw [show m + 64 + i = m + (64 + i) by ring, hu]
        congr 1
        ring
    · simp only [NativeEntropy.cacheBits, ↓reduceIte]
      rw [show m + 64 + 64 + i = m + (128 + i) by ring, hu]
      congr 1
      ring
    · simp only [Budget, NativeEntropy.need, NativeEntropy.cacheBits, ↓reduceIte]
      omega
    · simp only [NativeEntropy.cacheBits, hc, ↓reduceIte, Bool.false_eq_true]
      omega
  · -- the cached word
    have hce := h.cache_eq hc
    rw [he, add_zero] at hce
    simp only [NativeEntropy.cacheBits, hc, he, ↓reduceIte] at hu hb
    refine ⟨⟨le_rfl, hce, fun h' => by simp at h', fun i => ?_, rfl⟩, trivial, ?_, ?_⟩
    · simp only [NativeEntropy.cacheBits, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [← hu i]
    · simp only [Budget, NativeEntropy.need, NativeEntropy.cacheBits, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [NativeEntropy.cacheBits, hc, ↓reduceIte, Bool.false_eq_true]

theorem take_spec (m : Nat) (e : NativeEntropy) (h : Inv U τ m e) (k : Nat) (hk : k ≤ e.avail) :
    e.bits % 2^k = bitsAt (shift τ m) k ∧
      Inv U τ (m + k) { e with bits := e.bits / 2^k, avail := e.avail - k } := by
  refine ⟨by rw [h.bits_eq, bitsAt_mod _ _ _ hk], ⟨by have := h.avail_le; simp; omega, ?_, ?_, ?_, h.ok⟩⟩
  · simp only
    rw [h.bits_eq, bitsAt_div _ _ _ hk, shift_shift]
  · intro hc
    simp only at hc ⊢
    rw [h.cache_eq hc]
    congr 2
    omega
  · intro i
    show τ (m + k + (e.avail - k) + e.cacheBits + i) = _
    rw [← h.units i]
    congr 1
    omega

theorem drawLoop_done (count fuel written out : Nat) (e : NativeEntropy) (h : count ≤ written) :
    drawLoop U count fuel written out e = (out, e) := by
  cases fuel with
  | zero => rfl
  | succ fuel =>
    rw [drawLoop]
    exact ite_eq_right (by omega)

/-- One refill when the buffer is empty, otherwise nothing. -/
theorem refill_or (hU : UnitsOk U) (m r : Nat) (e : NativeEntropy) (h : Inv U τ m e) (hr : 1 ≤ r)
    (hb : Budget e r) :
    Inv U τ m (refill U e) ∧ Budget (refill U e) r ∧ 1 ≤ (refill U e).avail ∧
      (e.avail = 0 → (refill U e).avail = 64) ∧ (e.avail ≠ 0 → refill U e = e) ∧
      128 * e.counter + (refill U e).avail + (refill U e).cacheBits =
        128 * (refill U e).counter + e.avail + e.cacheBits := by
  by_cases he : e.avail = 0
  · obtain ⟨h1, h2, h3, h4⟩ := refill_spec hU m r e h he hr hb
    exact ⟨h1, h3, by omega, fun _ => h2, fun h' => absurd he h', h4⟩
  · have hr : refill U e = e := by unfold refill; exact ite_eq_right he
    rw [hr]
    exact ⟨h, hb, by omega, fun h' => absurd h' he, fun _ => rfl, rfl⟩

theorem loop_spec (hU : UnitsOk U) (count r m : Nat) (hc64 : count ≤ 64) (hcr : count ≤ r) :
    ∀ fuel written out e, Inv U τ (m + written) e → out = bitsAt (shift τ m) written →
    written ≤ count → Budget e (r - written) →
    (written = count ∨ (1 ≤ fuel ∧ (e.avail = 0 ∨ count - written ≤ e.avail)) ∨ 2 ≤ fuel) →
    (drawLoop U count fuel written out e).1 = bitsAt (shift τ m) count ∧
    Inv U τ (m + count) (drawLoop U count fuel written out e).2 ∧
    Budget (drawLoop U count fuel written out e).2 (r - count) ∧
    m + count + (drawLoop U count fuel written out e).2.avail +
        (drawLoop U count fuel written out e).2.cacheBits + 128 * e.counter =
      m + written + e.avail + e.cacheBits + 128 * (drawLoop U count fuel written out e).2.counter ∧
    (m + count + (drawLoop U count fuel written out e).2.avail) % 64 =
      (m + written + e.avail) % 64 ∧
    (written < count → (drawLoop U count fuel written out e).2.avail < 64) := by
  intro fuel
  induction fuel with
  | zero =>
    intro written out e h hout hwc hb hf
    have hw : written = count := by omega
    subst hw
    rw [drawLoop_done _ _ _ _ _ le_rfl]
    exact ⟨hout, h, hb, rfl, rfl, fun h' => absurd h' (lt_irrefl _)⟩
  | succ fuel ih =>
    intro written out e h hout hwc hb hf
    by_cases hw : written < count
    · obtain ⟨h1, hb1, hav1, hz1, hn1, hA1⟩ := refill_or hU (m + written) (r - written) e h
        (by omega) hb
      have hl : drawLoop U count (fuel + 1) written out e =
          drawLoop U count fuel (written + min (refill U e).avail (count - written))
            (out + (refill U e).bits % 2^(min (refill U e).avail (count - written)) * 2^written)
            { refill U e with bits := (refill U e).bits / 2^(min (refill U e).avail (count - written)),
                              avail := (refill U e).avail - min (refill U e).avail (count - written) } := by
        rw [drawLoop]
        exact ite_eq_left hw
      rw [hl]
      generalize ht : min (refill U e).avail (count - written) = take
      have htk : take ≤ (refill U e).avail := by omega
      obtain ⟨hc, h2⟩ := take_spec (m + written) (refill U e) h1 take htk
      rw [show m + written + take = m + (written + take) by ring] at h2
      have hout' : out + (refill U e).bits % 2^take * 2^written =
          bitsAt (shift τ m) (written + take) := by
        rw [hc, hout, bitsAt_add, shift_shift]
        ring
      have hb2 : Budget { refill U e with bits := (refill U e).bits / 2^take, avail := (refill U e).avail - take } (r - (written + take)) := by
        unfold Budget NativeEntropy.need NativeEntropy.cacheBits at hb1 ⊢
        simp only at hb1 ⊢
        split_ifs at hb1 ⊢ <;> omega
      have hfuel : written + take = count ∨
          (1 ≤ fuel ∧ ((refill U e).avail - take = 0 ∨ count - (written + take) ≤
            (refill U e).avail - take)) ∨ 2 ≤ fuel := by
        by_cases hd : take = count - written
        · left; omega
        · right; left
          refine ⟨?_, Or.inl (by omega)⟩
          rcases hf with hf | ⟨hf1, hf2 | hf2⟩ | hf
          · omega
          · have := hz1 hf2; omega
          · by_cases he : e.avail = 0
            · have := hz1 he; omega
            · have := hn1 he; rw [this] at ht; omega
          · omega
      obtain ⟨r1, r2, r3, r4, r5, r6⟩ := ih (written + take) _ _ h2 hout' (by omega) hb2 hfuel
      refine ⟨r1, r2, r3, ?_, ?_, fun _ => ?_⟩
      · simp only [NativeEntropy.cacheBits] at r4 hA1 ⊢
        omega
      · simp only at r5
        rw [r5]
        by_cases he : e.avail = 0
        · have := hz1 he; omega
        · have := hn1 he; rw [this] at htk ⊢; congr 1; omega
      · by_cases hd : written + take < count
        · exact r6 hd
        · rw [drawLoop_done _ _ _ _ _ (by omega)]
          have := h1.avail_le
          simp only
          omega
    · have hw' : written = count := by omega
      subst hw'
      rw [drawLoop_done _ _ _ _ _ le_rfl]
      exact ⟨hout, h, hb, rfl, rfl, fun h' => absurd h' (lt_irrefl _)⟩

/-- **`draw_bits` serves the next `w` bits of the stream**, never exhausts the
    counter within the budget, and keeps the buffer aligned to whole words. -/
theorem drawBits_spec (hU : UnitsOk U) (m r w : Nat) (e : NativeEntropy) (h : Inv U τ m e) (hw1 : 1 ≤ w)
    (hw : w ≤ 64) (hr : w ≤ r) (hb : Budget e r) :
    (drawBits U e w).1 = bitsAt (shift τ m) w ∧ Inv U τ (m + w) (drawBits U e w).2 ∧
    Budget (drawBits U e w).2 (r - w) ∧
    m + w + (drawBits U e w).2.avail + (drawBits U e w).2.cacheBits + 128 * e.counter =
      m + e.avail + e.cacheBits + 128 * (drawBits U e w).2.counter ∧
    (m + w + (drawBits U e w).2.avail) % 64 = (m + e.avail) % 64 ∧
    (drawBits U e w).2.avail < 64 := by
  unfold drawBits
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  by_cases hf : w < 64 ∧ w ≤ e.avail
  · rw [ite_eq_left hf]
    obtain ⟨h1, h2⟩ := take_spec m e h w hf.2
    have := h.avail_le
    refine ⟨h1, h2, ?_, ?_, ?_, ?_⟩
    · unfold Budget NativeEntropy.need NativeEntropy.cacheBits at hb ⊢
      simp only at hb ⊢
      split_ifs at hb ⊢ <;> omega
    · simp only [NativeEntropy.cacheBits]
      omega
    · simp only
      congr 1
      omega
    · simp only
      omega
  · rw [ite_eq_right hf]
    have := loop_spec hU w r m hw hr 3 0 0 e (by simpa using h) (by simp [bitsAt]) (by omega)
      (by simpa using hb) (Or.inr (Or.inr (by omega)))
    simp only [add_zero] at this
    obtain ⟨r1, r2, r3, r4, r5, r6⟩ := this
    exact ⟨r1, r2, r3, r4, r5, r6 (by omega)⟩

/-! ### Running a program on the stream -/

/-- Each read of a program served by `draw_bits`. -/
def runStream {X : Type} (U : Nat → Nat × Nat) : BitProg X → NativeEntropy → X × NativeEntropy
  | BitProg.done x, e => (x, e)
  | BitProg.read w k, e => runStream U (k (drawBits U e w).1) (drawBits U e w).2

/-- **Served by `draw_bits`, a program reads exactly the stream bits that
    `BitProg.run` reads**, and no counter check fails within the budget. -/
theorem runStream_spec {X : Type} (hU : UnitsOk U) : ∀ (p : BitProg X) (m r : Nat) (e : NativeEntropy),
    Inv U τ m e → Reads p r → Widths p → Budget e r →
    (runStream U p e).1 = (run p (shift τ m)).1 ∧
    Inv U τ (m + (run p (shift τ m)).2) (runStream U p e).2 ∧
    Budget (runStream U p e).2 (r - (run p (shift τ m)).2) ∧
    m + (run p (shift τ m)).2 + (runStream U p e).2.avail + (runStream U p e).2.cacheBits +
        128 * e.counter = m + e.avail + e.cacheBits + 128 * (runStream U p e).2.counter ∧
    (m + (run p (shift τ m)).2 + (runStream U p e).2.avail) % 64 = (m + e.avail) % 64 ∧
    ((run p (shift τ m)).2 = 0 ∨ (runStream U p e).2.avail < 64)
  | BitProg.done x, m, r, e, h, _, _, hb => by
    refine ⟨rfl, ?_, ?_, ?_, ?_, Or.inl rfl⟩ <;> simp only [runStream, run, add_zero, Nat.sub_zero]
    · exact h
    · exact hb
  | BitProg.read w k, m, r, e, h, ⟨hwr, hk⟩, ⟨hw1, hw64, hwk⟩, hb => by
    obtain ⟨d1, d2, d3, d4, d5, d6⟩ := drawBits_spec hU m r w e h hw1 hw64 hwr hb
    have hv : (drawBits U e w).1 < 2^w := by rw [d1]; exact bitsAt_lt _ _
    obtain ⟨i1, i2, i3, i4, i5, i6⟩ := runStream_spec hU (k (drawBits U e w).1) (m + w) (r - w) _ d2
      (hk _ hv) (hwk _) d3
    simp only [runStream, run]
    rw [← d1, shift_shift]
    refine ⟨i1, ?_, ?_, ?_, ?_, ?_⟩
    · rwa [← Nat.add_assoc]
    · rwa [Nat.sub_sub] at i3
    · omega
    · omega
    · rcases i6 with h6 | h6
      · rw [h6] at i5 ⊢
        right
        have : (runStream U (k (drawBits U e w).1) (drawBits U e w).2).2 =
            (drawBits U e w).2 := by
          cases hk' : k (drawBits U e w).1 with
          | done x => simp [runStream]
          | read w' k' =>
            have hw' := (hwk (drawBits U e w).1)
            rw [hk'] at hw'
            have hw'1 := hw'.1
            have hrun := congrArg (fun p => (run p (shift τ (m + w))).2) hk'
            simp only [run] at hrun
            omega
        rw [this]
        exact d6
      · exact Or.inr h6

/-! ### The producer's start, its exported tail, and the finalizer's resume -/

/-- `entropy_preload_first(e, lo, hi)` after `entropy_init`: unit 0 is loaded. -/
def preload (U : Nat → Nat × Nat) : NativeEntropy :=
  { counter := 1, cache := (U 0).2, hasCache := true, bits := (U 0).1, avail := 64,
    failed := false }

theorem preload_inv (hU : UnitsOk U) : Inv U (streamOf U) 0 (preload U) where
  avail_le := le_rfl
  bits_eq := by
    simp only [preload]
    have := stream_lo U 0 (hU 0).1
    simpa using this.symm
  cache_eq := fun _ => by
    simp only [preload]
    have := stream_hi U 0 (hU 0).2
    simpa using this.symm
  units := fun i => by simp [preload, NativeEntropy.cacheBits]
  ok := rfl

/-- `entropy_export_tail64`: `(bits, next_counter, count)`. -/
def exportTail (e : NativeEntropy) : Nat × Nat × Nat :=
  let count := min (e.avail + e.cacheBits) 64
  (e.bits % 2^e.avail + (if e.avail < count then e.cache % 2^(count - e.avail) * 2^e.avail else 0),
    e.counter, count)

/-- `entropy_resume_from_tail`. -/
def resumeTail (tail : Nat × Nat × Nat) : NativeEntropy :=
  { counter := tail.2.1, cache := 0, hasCache := false, bits := tail.1 % 2^tail.2.2,
    avail := tail.2.2, failed := false }

/-- The producer's state after `n` bits: `n + available + 64·has_cache` is the
    first bit of unit `counter`, the buffer ends on a word boundary, and the
    buffer is not full after a draw. -/
def Aligned (n : Nat) (e : NativeEntropy) : Prop :=
  n + e.avail + e.cacheBits = 128 * e.counter ∧ (n + e.avail) % 64 = 0 ∧ (n = 0 ∨ e.avail < 64) ∧
    (n = 0 → e.avail = 64)

theorem aligned_tail (n : Nat) (e : NativeEntropy) (h : Aligned n e) (hav : e.avail ≤ 64) :
    (exportTail e).2.2 = tailCarry n ∧ (exportTail e).2.1 = tailCounter n ∧
    n + tailCarry n + tailSkip n = 128 * e.counter := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  unfold exportTail tailSkip tailCarry tailCounter wordsServed NativeEntropy.cacheBits at *
  simp only
  cases hc : e.hasCache <;> simp only [hc, Bool.false_eq_true, ↓reduceIte] at h1 ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> (try split_ifs) <;> omega

/-- **Export and resume**: the finalizer's stream is the carried tail of the
    producer's buffer, then the stream from unit `counter`: `gapTape`. -/
theorem export_resume (n : Nat) (e : NativeEntropy) (h : Inv U (streamOf U) n e) (ha : Aligned n e) :
    Inv U (gapTape (tailCarry n) (tailSkip n) (shift (streamOf U) n)) 0
      (resumeTail (exportTail e)) := by
  obtain ⟨t1, t2, t3⟩ := aligned_tail n e ha h.avail_le
  have hav := h.avail_le
  -- the exported bits are the next `count` stream bits
  have hbits : (exportTail e).1 = bitsAt (shift (streamOf U) n) (exportTail e).2.2 := by
    unfold exportTail
    simp only
    rw [h.bits_eq, Nat.mod_eq_of_lt (bitsAt_lt _ _)]
    split_ifs with hlt
    · have hc : e.hasCache = true := by
        unfold NativeEntropy.cacheBits at hlt; cases hc : e.hasCache <;> simp_all
      rw [h.cache_eq hc, bitsAt_mod _ _ _ (by omega), ← shift_shift,
        show min (e.avail + e.cacheBits) 64 = e.avail + (min (e.avail + e.cacheBits) 64 - e.avail)
          by omega, bitsAt_add, Nat.add_sub_cancel_left]
      ring
    · rw [show min (e.avail + e.cacheBits) 64 = e.avail by omega]
      simp
  have hcnt : e.counter = tailCounter n := t2
  refine ⟨?_, ?_, fun hc => by simp [resumeTail] at hc, fun i => ?_, rfl⟩
  · show (exportTail e).2.2 ≤ 64
    unfold exportTail
    simp only
    omega
  · simp only [resumeTail, shift_zero]
    rw [hbits, Nat.mod_eq_of_lt (bitsAt_lt _ _), t1]
    exact bitsAt_congr _ _ _ fun i hi => by
      simp only [gapTape, ite_eq_left hi]
  · simp only [resumeTail, NativeEntropy.cacheBits, Bool.false_eq_true, ↓reduceIte, zero_add, add_zero]
    rw [t1, show (exportTail e).2.1 = e.counter from rfl, hcnt]
    unfold gapTape shift
    rw [ite_eq_right (by omega)]
    congr 1
    omega

/-! ### The accepted trace -/

/-- `trace_pack`: `(prefix, tail_bits, producer_counter, k_and_count)`, or failure. -/
def tracePack (k raw : Nat) (tail : Nat × Nat × Nat) : Option (Nat × Nat × Nat × Nat) :=
  if K < k then none
  else if 64 < tail.2.2 then none
  else if 2^36 ≤ tail.2.1 then none
  else some (raw, tail.1, tail.2.1 % 2^32, k + tail.2.1 / 2^32 * 2^20 + tail.2.2 * 2^24)

/-- `trace_k`, `trace_prefix` and `trace_tail`. -/
def traceUnpack (tr : Nat × Nat × Nat × Nat) : Nat × Nat × (Nat × Nat × Nat) :=
  (tr.2.2.2 % 2^20, tr.1,
    (tr.2.1, tr.2.2.1 + tr.2.2.2 / 2^20 % 2^4 * 2^32, tr.2.2.2 / 2^24 % 2^7))

/-- **The trace round trip**: within the bounds `trace_pack` checks, unpacking
    returns the shell, the packed prefix and the tail. -/
theorem trace_roundtrip (k raw : Nat) (tail : Nat × Nat × Nat) (hk : k ≤ K)
    (hc : tail.2.2 ≤ 64) (hn : tail.2.1 < 2^36) :
    tracePack k raw tail = some (raw, tail.1, tail.2.1 % 2^32,
      k + tail.2.1 / 2^32 * 2^20 + tail.2.2 * 2^24) ∧
    traceUnpack (raw, tail.1, tail.2.1 % 2^32, k + tail.2.1 / 2^32 * 2^20 + tail.2.2 * 2^24) =
      (k, raw, tail) := by
  have hK : K < 2^20 := by unfold K; norm_num
  refine ⟨?_, ?_⟩
  · unfold tracePack
    rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  · obtain ⟨b, n, c⟩ := tail
    simp only at hc hn ⊢
    unfold traceUnpack
    simp only [Prod.mk.injEq]
    refine ⟨by omega, trivial, trivial, by omega, by omega⟩

/-- `packed_from_raw(P, d / 4)`, read back by `packed_prefix` and `packed_depth`. -/
theorem packed_roundtrip (P d : Nat) (hd : d = 8 ∨ d = 60) :
    (P * 16 + d / 4) / 16 = P ∧ (P * 16 + d / 4) % 16 * 4 = d := by
  rcases hd with rfl | rfl <;> omega

/-! ### One coordinate -/

/-- One coordinate on the mirrored stream of units `U`: the producer from the
    preloaded unit 0 (`proposal_step` under the budget), `trace_pack` of the
    accepted shell, packed prefix and exported tail, then `trace_k`/`trace_tail`,
    `entropy_resume_from_tail` and `finalize_normalized`. -/
def releaseStream {Out : Type} (U : Nat → Nat × Nat) (ψ : ℤ → Out) (R : ℤ) (t : Nat) (C : ℤ) :
    Option Out :=
  match (runStream U (attemptsProg proposalProg M) (preload U)).1 with
  | none => none
  | some (k, P, d) =>
    match tracePack k (P * 16 + d / 4) (exportTail (runStream U (attemptsProg proposalProg M) (preload U)).2) with
    | none => none
    | some tr =>
      (runStream U (finalizeProg ψ R t C (some ((traceUnpack tr).1, (traceUnpack tr).2.1 / 16,
        (traceUnpack tr).2.1 % 16 * 4))) (resumeTail (traceUnpack tr).2.2)).1

/-- **The mirrored native coordinate is `releaseTape` on its stream**: the
    producer and the finalizer read exactly the stream bits of the tape model,
    every `draw_u64` counter check passes (the budget comes from the certificate
    `resource_ok`), and the trace fields are within the bounds `trace_pack`
    checks. With `releaseTape_law`, on uniform units its law is `release`. -/
theorem releaseStream_eq {Out : Type} (hU : UnitsOk U) (ψ : ℤ → Out) (R : ℤ) (t : Nat)
    (hR : 0 ≤ R) (ht : 1 ≤ t) (C : ℤ) :
    releaseStream U ψ R t C = releaseTape ψ R t C (streamOf U) := by
  have hres := resource_ok
  have hN : 3 ≤ entropyUnits := by unfold entropyUnits; norm_num
  have hN36 : entropyUnits < 2^36 := by unfold entropyUnits; norm_num
  have hb0 : Budget (preload U) (M * proposalBits) := by
    unfold Budget NativeEntropy.need NativeEntropy.cacheBits preload
    simp only [↓reduceIte]
    generalize M * proposalBits = Lp at hres
    omega
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := runStream_spec hU (attemptsProg proposalProg M) 0 (M * proposalBits)
    (preload U) (preload_inv hU) (attemptsProg_reads M) (attemptsProg_widths M) hb0
  simp only [shift_zero, zero_add] at p1 p2 p3 p4 p5 p6
  have hn1 := attemptsProg_reads_one (streamOf U)
  have hnle := Reads.run_le _ _ (streamOf U) (attemptsProg_reads M)
  have hgood := Outputs.run _ _ (streamOf U) (attemptsProg_outputs M)
  have hshell := Outputs.run _ _ (streamOf U) (attemptsProg_shell M)
  generalize hrun : run (attemptsProg proposalProg M) (streamOf U) = res at *
  obtain ⟨o, n⟩ := res
  simp only at p1 p2 p3 p4 p5 p6 hn1 hnle hgood hshell
  generalize hst : (runStream U (attemptsProg proposalProg M) (preload U)).2 = e at *
  have hal : Aligned n e := by
    unfold Aligned NativeEntropy.cacheBits
    simp only [preload, NativeEntropy.cacheBits, ↓reduceIte] at p4 p5
    generalize (if e.hasCache = true then 64 else 0) = cb at p4 ⊢
    refine ⟨by omega, by omega, by omega, by omega⟩
  obtain ⟨t1, t2, t3⟩ := aligned_tail n e hal p2.avail_le
  have hb := tail_bounds n
  unfold releaseStream releaseTape
  rw [hst, hrun, p1]
  simp only
  rcases o with _ | ⟨k, P, d⟩
  · rfl
  · simp only
    have hcount : (exportTail e).2.2 ≤ 64 := by unfold exportTail; simp only; omega
    have hctr : (exportTail e).2.1 < 2^36 := by
      rw [t2]
      generalize M * proposalBits = Lp at hres hnle
      omega
    obtain ⟨r1, r2⟩ := trace_roundtrip k (P * 16 + d / 4) (exportTail e) hshell hcount hctr
    rw [r1]
    simp only
    rw [r2]
    simp only
    obtain ⟨q1, q2⟩ := packed_roundtrip P d hgood
    rw [q1, q2]
    have hres' := export_resume n e p2 hal
    have hbf : Budget (resumeTail (exportTail e)) 37 := by
      unfold Budget NativeEntropy.need NativeEntropy.cacheBits resumeTail
      simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [t2]
      generalize M * proposalBits = Lp at hres hnle
      omega
    obtain ⟨f1, -⟩ := runStream_spec hU (finalizeProg ψ R t C (some (k, P, d))) 0 37 _ hres'
      (finalizeProg_reads ψ R t hR ht C _ hgood) (finalizeProg_widths ψ R t C _) hbf
    rw [f1, shift_zero]

/-! ### `draw_ones_run` -/

/-- Lowest set bit at or above `i`, with `f` more positions to look at. -/
def ctzFrom (x : Nat) : Nat → Nat → Nat
  | 0, i => i
  | f+1, i => if x / 2^i % 2 = 1 then i else ctzFrom x f (i + 1)

/-- `ctz64`: the index of the lowest set bit, or 64. -/
def ctz64 (x : Nat) : Nat := ctzFrom x 64 0

theorem ctzFrom_spec (x : Nat) : ∀ f i, (∀ j < i, x / 2^j % 2 = 0) →
    i ≤ ctzFrom x f i ∧ ctzFrom x f i ≤ i + f ∧ (∀ j < ctzFrom x f i, x / 2^j % 2 = 0) ∧
      (ctzFrom x f i < i + f → x / 2^(ctzFrom x f i) % 2 = 1)
  | 0, i, h => by simp only [ctzFrom]; exact ⟨le_rfl, by omega, h, fun h' => by omega⟩
  | f+1, i, h => by
    rw [ctzFrom]
    by_cases hb : x / 2^i % 2 = 1
    · rw [ite_eq_left hb]
      exact ⟨le_rfl, by omega, h, fun _ => hb⟩
    · rw [ite_eq_right hb]
      obtain ⟨a1, a2, a3, a4⟩ := ctzFrom_spec x f (i + 1) fun j hj => by
        by_cases hji : j < i
        · exact h j hji
        · have : j = i := by omega
          subst this; omega
      exact ⟨by omega, by omega, a3, fun h' => a4 (by omega)⟩

theorem ctz64_spec (x : Nat) :
    ctz64 x ≤ 64 ∧ (∀ j < ctz64 x, x / 2^j % 2 = 0) ∧ (ctz64 x < 64 → x / 2^(ctz64 x) % 2 = 1) := by
  obtain ⟨-, a2, a3, a4⟩ := ctzFrom_spec x 64 0 fun j hj => absurd hj (Nat.not_lt_zero _)
  exact ⟨a2, a3, fun h => a4 h⟩

/-- Bits of a complement. -/
theorem comp_bit : ∀ (i n b : Nat), b < 2^n → i < n →
    (2^n - 1 - b) / 2^i % 2 = 1 - b / 2^i % 2
  | 0, n, b, hb, hi => by
    have : 2^n % 2 = 0 := by
      obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
      rw [pow_succ]; omega
    simp only [pow_zero, Nat.div_one]
    omega
  | i+1, n, b, hb, hi => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have h2 : (2^(n'+1) - 1 - b) / 2 = 2^n' - 1 - b / 2 := by rw [pow_succ] at hb ⊢; omega
    have hb' : b / 2 < 2^n' := by rw [pow_succ] at hb; omega
    rw [show (2:ℕ)^(i+1) = 2 * 2^i from pow_succ' 2 i, ← Nat.div_div_eq_div_mul,
      ← Nat.div_div_eq_div_mul b, h2]
    exact comp_bit i n' (b / 2) hb' (by omega)

theorem bitsAt_bit (t : Nat → Fin 2) (a i : Nat) (hi : i < a) :
    bitsAt t a / 2^i % 2 = t i := by
  rw [bitsAt_div _ _ _ hi.le]
  have := bitsAt_mod (shift t i) 1 (a - i) (by omega)
  rw [pow_one] at this
  rw [this]
  simp [bitsAt, shift]

theorem run_map {X Y : Type} (p : BitProg X) (f : X → Y) (t : Nat → Fin 2) :
    run (p.map f) t = (f (run p t).1, (run p t).2) := by
  unfold BitProg.map
  rw [run_bind]
  simp [run]

theorem bitsAt_one (t : Nat → Fin 2) : bitsAt t 1 = (t 0 : Nat) := by simp [bitsAt]

/-- A run of `j` ones at the start of the tape. -/
theorem onesRun_ones : ∀ (j L : Nat) (t : Nat → Fin 2), j ≤ L → (∀ i < j, t i = 1) →
    run (onesRun L) t = (j + (run (onesRun (L - j)) (shift t j)).1,
      j + (run (onesRun (L - j)) (shift t j)).2)
  | 0, L, t, _, _ => by simp [shift_zero]
  | j+1, L, t, hj, h => by
    obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
    have h0 : bitsAt t 1 = 1 := by rw [bitsAt_one, h 0 (by omega)]; rfl
    rw [onesRun]
    simp only [run]
    rw [h0, ite_eq_left rfl, run_map, onesRun_ones j L' (shift t 1) (by omega)
      (fun i hi => by simp only [shift]; rw [h (1 + i) (by omega)]), shift_shift,
      show L' + 1 - (j + 1) = L' - j by omega, Nat.add_comm 1 j]
    simp only [Prod.mk.injEq]
    constructor <;> omega

theorem onesRun_zero_bit (L : Nat) (t : Nat → Fin 2) (hL : 1 ≤ L) (h0 : t 0 = 0) :
    run (onesRun L) t = (0, 1) := by
  obtain ⟨L', rfl⟩ : ∃ L', L = L' + 1 := ⟨L - 1, by omega⟩
  have hb : bitsAt t 1 = 0 := by rw [bitsAt_one, h0]; rfl
  rw [onesRun]
  simp only [run]
  rw [hb, ite_eq_right (by decide)]
  rfl

/-- The scan loop of `draw_ones_run`, `n` ones counted so far. -/
def onesLoop (U : Nat → Nat × Nat) (limit : Nat) : Nat → Nat → NativeEntropy → Nat × Bool × NativeEntropy
  | 0, n, e => (n, false, e)
  | fuel+1, n, e =>
    if n < limit then
      let e1 := refill U e
      let mm := min (limit - n) e1.avail
      let z := min (ctz64 (2^64 - 1 - e1.bits)) mm
      let take := if z < mm then z + 1 else mm
      if z < mm then (n + z, true, { e1 with bits := e1.bits / 2^take, avail := e1.avail - take })
      else onesLoop U limit fuel (n + mm) { e1 with bits := e1.bits / 2^take, avail := e1.avail - take }
    else (n, false, e)

/-- `draw_ones_run(e, limit, &terminated)`: the count and `terminated`. -/
def drawOnesRun (U : Nat → Nat × Nat) (e : NativeEntropy) (limit : Nat) : Nat × Bool × NativeEntropy :=
  onesLoop U limit (limit + 1) 0 e

theorem onesLoop_done (limit fuel n : Nat) (e : NativeEntropy) (h : limit ≤ n) :
    onesLoop U limit fuel n e = (n, false, e) := by
  cases fuel with
  | zero => rfl
  | succ fuel => rw [onesLoop]; exact ite_eq_right (by omega)

theorem onesLoop_spec (hU : UnitsOk U) (limit r m0 : Nat) (hlr : limit ≤ r) :
    ∀ fuel n e, Inv U τ (m0 + n) e → n ≤ limit → (∀ i < n, τ (m0 + i) = 1) →
    Budget e (r - n) → limit - n < fuel →
    (onesLoop U limit fuel n e).1 = (run (onesRun limit) (shift τ m0)).1 ∧
    (onesLoop U limit fuel n e).2.1 = decide ((run (onesRun limit) (shift τ m0)).1 < limit) ∧
    Inv U τ (m0 + (run (onesRun limit) (shift τ m0)).2) (onesLoop U limit fuel n e).2.2 ∧
    Budget (onesLoop U limit fuel n e).2.2 (r - (run (onesRun limit) (shift τ m0)).2) ∧
    m0 + (run (onesRun limit) (shift τ m0)).2 + (onesLoop U limit fuel n e).2.2.avail +
        (onesLoop U limit fuel n e).2.2.cacheBits + 128 * e.counter =
      m0 + n + e.avail + e.cacheBits + 128 * (onesLoop U limit fuel n e).2.2.counter ∧
    (m0 + (run (onesRun limit) (shift τ m0)).2 + (onesLoop U limit fuel n e).2.2.avail) % 64 =
      (m0 + n + e.avail) % 64 ∧
    (n < limit → (onesLoop U limit fuel n e).2.2.avail < 64) := by
  intro fuel
  induction fuel with
  | zero => intro n e _ _ _ _ hf; omega
  | succ fuel ih =>
    intro n e h hn hones hb hf
    by_cases hnl : n < limit
    · obtain ⟨h1, hb1, hav1, hz1, hn1, hA1⟩ := refill_or hU (m0 + n) (r - n) e h (by omega) hb
      generalize he1 : refill U e = e1 at h1 hb1 hav1 hz1 hn1 hA1
      have hl : onesLoop U limit (fuel + 1) n e =
          let mm := min (limit - n) e1.avail
          let z := min (ctz64 (2^64 - 1 - e1.bits)) mm
          let take := if z < mm then z + 1 else mm
          if z < mm then (n + z, true, { e1 with bits := e1.bits / 2^take, avail := e1.avail - take })
          else onesLoop U limit fuel (n + mm)
            { e1 with bits := e1.bits / 2^take, avail := e1.avail - take } := by
        rw [onesLoop, ite_eq_left hnl, he1]
      rw [hl]
      simp only
      generalize hmm : min (limit - n) e1.avail = mm
      generalize hz : min (ctz64 (2^64 - 1 - e1.bits)) mm = z
      have hav64 := h1.avail_le
      have hbits := h1.bits_eq
      have hblt : e1.bits < 2^64 := by
        rw [hbits]
        exact lt_of_lt_of_le (bitsAt_lt _ _) (Nat.pow_le_pow_right (by norm_num) hav64)
      obtain ⟨c1, c2, c3⟩ := ctz64_spec (2^64 - 1 - e1.bits)
      -- the bits the scan saw
      have hF1 : ∀ i < z, τ (m0 + n + i) = 1 := by
        intro i hi
        have h2 := c2 i (by omega)
        rw [comp_bit i 64 _ hblt (by omega), hbits, bitsAt_bit _ _ _ (by omega)] at h2
        simp only [shift] at h2
        exact Fin.ext (by have := (τ (m0 + n + i)).isLt; omega)
      have hones' : ∀ i < n + z, τ (m0 + i) = 1 := fun i hi => by
        by_cases hin : i < n
        · exact hones i hin
        · have := hF1 (i - n) (by omega); rwa [show m0 + n + (i - n) = m0 + i by omega] at this
      have htr := onesRun_ones (n + z) limit (shift τ m0) (by omega)
        (fun i hi => by simp only [shift]; exact hones' i hi)
      rw [shift_shift] at htr
      by_cases hzm : z < mm
      · have hF2 : τ (m0 + n + z) = 0 := by
          have h3 := c3 (by omega)
          rw [show ctz64 (2^64 - 1 - e1.bits) = z by omega, comp_bit z 64 _ hblt (by omega), hbits,
            bitsAt_bit _ _ _ (by omega)] at h3
          simp only [shift] at h3
          exact Fin.ext (by have := (τ (m0 + n + z)).isLt; omega)
        have h0 := onesRun_zero_bit (limit - (n + z)) (shift τ (m0 + (n + z))) (by omega)
          (by simp only [shift, add_zero]; rwa [← Nat.add_assoc])
        rw [h0] at htr
        rw [ite_eq_left hzm, ite_eq_left hzm, htr]
        obtain ⟨k1, k2⟩ := take_spec (m0 + n) e1 h1 (z + 1) (by omega)
        refine ⟨by simp, by simp; omega, ?_, ?_, ?_, ?_, fun _ => ?_⟩
        · simpa [Nat.add_assoc] using k2
        · unfold Budget NativeEntropy.need NativeEntropy.cacheBits at hb1 ⊢
          simp only at hb1 ⊢
          split_ifs at hb1 ⊢ <;> omega
        · simp only [NativeEntropy.cacheBits] at hA1 ⊢
          omega
        · simp only
          by_cases he : e.avail = 0
          · have := hz1 he
            omega
          · have := hn1 he; rw [← this]; congr 1; omega
        · simp only; omega
      · rw [ite_eq_right hzm, ite_eq_right hzm]
        have hzmm : z = mm := by omega
        subst hzmm
        obtain ⟨k1, k2⟩ := take_spec (m0 + n) e1 h1 z (by omega)
        rw [Nat.add_assoc] at k2
        have hb2 : Budget { e1 with bits := e1.bits / 2^z, avail := e1.avail - z } (r - (n + z)) := by
          unfold Budget NativeEntropy.need NativeEntropy.cacheBits at hb1 ⊢
          simp only at hb1 ⊢
          split_ifs at hb1 ⊢ <;> omega
        obtain ⟨i1, i2, i3, i4, i5, i6, i7⟩ := ih (n + z) _ k2 (by omega) hones' hb2 (by omega)
        refine ⟨i1, i2, i3, i4, ?_, ?_, fun _ => ?_⟩
        · simp only [NativeEntropy.cacheBits] at i5 hA1 ⊢
          omega
        · rw [i6]
          simp only
          by_cases he : e.avail = 0
          · have := hz1 he
            omega
          · have := hn1 he; rw [← this]; congr 1; omega
        · by_cases hl' : n + z < limit
          · exact i7 hl'
          · rw [onesLoop_done _ _ _ _ (by omega)]
            simp only
            omega
    · have hnl' : n = limit := by omega
      subst hnl'
      rw [onesLoop_done _ _ _ _ le_rfl]
      have htr := onesRun_ones n n (shift τ m0) le_rfl
        (fun i hi => by simp only [shift]; exact hones i hi)
      rw [Nat.sub_self] at htr
      simp only [onesRun, run, add_zero] at htr
      rw [htr]
      exact ⟨rfl, by simp, h, hb, rfl, rfl, fun h' => absurd h' (lt_irrefl _)⟩

/-- **`draw_ones_run` is `onesRun`**: the count of leading ones (capped at the
    limit), `terminated` iff it is below the limit, and the bits consumed. -/
theorem drawOnesRun_spec (hU : UnitsOk U) (m r limit : Nat) (e : NativeEntropy) (h : Inv U τ m e)
    (hlr : limit ≤ r) (hb : Budget e r) :
    (drawOnesRun U e limit).1 = (run (onesRun limit) (shift τ m)).1 ∧
    (drawOnesRun U e limit).2.1 = decide ((run (onesRun limit) (shift τ m)).1 < limit) ∧
    Inv U τ (m + (run (onesRun limit) (shift τ m)).2) (drawOnesRun U e limit).2.2 ∧
    Budget (drawOnesRun U e limit).2.2 (r - (run (onesRun limit) (shift τ m)).2) ∧
    m + (run (onesRun limit) (shift τ m)).2 + (drawOnesRun U e limit).2.2.avail +
        (drawOnesRun U e limit).2.2.cacheBits + 128 * e.counter =
      m + e.avail + e.cacheBits + 128 * (drawOnesRun U e limit).2.2.counter ∧
    (m + (run (onesRun limit) (shift τ m)).2 + (drawOnesRun U e limit).2.2.avail) % 64 =
      (m + e.avail) % 64 ∧
    (0 < limit → (drawOnesRun U e limit).2.2.avail < 64) := by
  have := onesLoop_spec hU limit r m hlr (limit + 1) 0 e (by simpa using h) (Nat.zero_le _)
    (fun i hi => absurd hi (Nat.not_lt_zero _)) (by simpa using hb) (by omega)
  simpa [drawOnesRun] using this

/-- Two states serving the same position, with the same word alignment and the
    same units fetched, agree on every field `draw_u64`, `draw_bits` and
    `entropy_export_tail64` read (the cache word only when it is valid). -/
theorem inv_unique (m : Nat) (e1 e2 : NativeEntropy) (h1 : Inv U τ m e1) (h2 : Inv U τ m e2)
    (ha1 : e1.avail < 64) (ha2 : e2.avail < 64) (hmod : (m + e1.avail) % 64 = (m + e2.avail) % 64)
    (hpos : m + e1.avail + e1.cacheBits + 128 * e2.counter =
      m + e2.avail + e2.cacheBits + 128 * e1.counter) :
    e1.counter = e2.counter ∧ e1.hasCache = e2.hasCache ∧ e1.bits = e2.bits ∧
      e1.avail = e2.avail ∧ e1.failed = e2.failed ∧
      (e1.hasCache = true → e1.cache = e2.cache) := by
  have hav : e1.avail = e2.avail := by omega
  have hc : e1.hasCache = e2.hasCache ∧ e1.counter = e2.counter := by
    unfold NativeEntropy.cacheBits at hpos
    cases hc1 : e1.hasCache <;> cases hc2 : e2.hasCache <;>
      simp only [hc1, hc2, Bool.false_eq_true, ↓reduceIte, true_and, reduceCtorEq, false_and] at hpos ⊢ <;> omega
  refine ⟨hc.2, hc.1, by rw [h1.bits_eq, h2.bits_eq, hav], hav, by rw [h1.ok, h2.ok],
    fun h' => ?_⟩
  rw [h1.cache_eq h', h2.cache_eq (hc.1 ▸ h'), hav]

/-- **The word-at-a-time scan of `draw_ones_run` and the bit-at-a-time reads of
    `onesRun` agree**: the same count, and final states that agree on every
    live field. -/
theorem drawOnesRun_agrees (hU : UnitsOk U) (m r limit : Nat) (e : NativeEntropy) (h : Inv U τ m e)
    (hl : 1 ≤ limit) (hlr : limit ≤ r) (hb : Budget e r) :
    (drawOnesRun U e limit).1 = (runStream U (onesRun limit) e).1 ∧
    (drawOnesRun U e limit).2.1 = decide ((runStream U (onesRun limit) e).1 < limit) ∧
    let e1 := (drawOnesRun U e limit).2.2
    let e2 := (runStream U (onesRun limit) e).2
    e1.counter = e2.counter ∧ e1.hasCache = e2.hasCache ∧ e1.bits = e2.bits ∧
      e1.avail = e2.avail ∧ e1.failed = e2.failed ∧ (e1.hasCache = true → e1.cache = e2.cache) := by
  obtain ⟨d1, d2, d3, -, d5, d6, d7⟩ := drawOnesRun_spec hU m r limit e h hlr hb
  obtain ⟨i1, i2, -, i4, i5, i6⟩ := runStream_spec hU (onesRun limit) m r e h
    (Reads.mono _ _ _ (onesRun_reads limit) hlr) (onesRun_widths limit) hb
  have hpos : 1 ≤ (run (onesRun limit) (shift τ m)).2 := by
    obtain ⟨L', rfl⟩ : ∃ L', limit = L' + 1 := ⟨limit - 1, by omega⟩
    rw [onesRun]
    simp only [run]
    omega
  rw [i1]
  refine ⟨d1, d2, ?_⟩
  simp only
  exact inv_unique _ _ _ d3 i2 (d7 (by omega)) (by omega) (by omega) (by omega)

end OpenDPKernels
