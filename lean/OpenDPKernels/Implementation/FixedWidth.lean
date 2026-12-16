module

public import OpenDPKernels.Implementation.Resolve
public import OpenDPKernels.Implementation.Accept
public import Mathlib.Data.Nat.Bitwise

@[expose] public section

/-! Fixed-width arithmetic of the native kernels.

The exact functions of the Lean reference (`threshold`, `chunkAt`,
`resolveIndex`, `rnEven`, `round24`) are computed natively in `uint64_t`,
`int64_t` and `unsigned __int128`. This file writes each routine as a literal
mirror over `Nat`/`ℤ`: every `uint64_t` result that can exceed 64 bits is
reduced `% 2^64`, `>>`/`<<`/`&`/`|` are `>>>`/`<<<`/`&&&`/`|||`, an `int64_t`
is an integer, and a signed `>>` is floor division. Each theorem proves the
mirror equals the exact function under the native ranges, and that no step
wraps, overflows a signed type or shifts by 64 or more (undefined behaviour in
C). The transcription of the C source into these mirrors, the 128-bit product
`k2_mul_wide`/`__umul64hi`, and the IEEE round-to-nearest-even conversion
`(float)v`/`__ull2float_rn` of a `uint64_t` are not proved here; the first two
are differential-tested (`tests/native/diff.cpp`), and the last is a stated
hypothesis. -/

namespace OpenDPKernels

open OpenDP

/-! ### Word helpers -/

theorem shr_eq (x s : Nat) : x >>> s = x / 2^s := Nat.shiftRight_eq_div_pow x s
theorem shl_eq (x s : Nat) : x <<< s = x * 2^s := Nat.shiftLeft_eq x s
theorem and_mask (x w : Nat) : x &&& (2^w - 1) = x % 2^w := Nat.and_two_pow_sub_one_eq_mod x w

/-- A disjoint `|`: high part shifted above a low part that fits. -/
theorem mul_pow_or_eq_add (a b n : Nat) (hb : b < 2^n) : a * 2^n ||| b = a * 2^n + b := by
  rw [← shl_eq, ← Nat.shiftLeft_add_eq_or_of_lt hb]

theorem or_mul_pow_eq_add (a b n : Nat) (hb : b < 2^n) : b ||| a * 2^n = a * 2^n + b := by
  rw [Nat.lor_comm, mul_pow_or_eq_add a b n hb]

/-! ### `k2_threshold_bits` -/

/-- `k2_threshold_bits(n, E, p, w)`; `s = n + 63u - p - w` is a `uint64_t`
    difference, which wraps (written with `2·2^64` added so that `Nat`
    subtraction does not truncate, for `p, w < 2^64`). -/
def k2ThresholdBits (n E p w : Nat) : Nat :=
  let s := (n + 63 + 2 * 2^64 - p - w) % 2^64
  if 64 ≤ s then 0 else (E >>> s) &&& ((1 <<< w) - 1)

/-- The bits `[p, p+w)` of the `(n+63)`-bit threshold, MSB first, when `s` does
    not wrap: `p + w ≤ n + 63 < 2^64`. -/
theorem k2ThresholdBits_eq (n E p w : Nat) (hE : E < 2^64) (hpw : p + w ≤ n + 63)
    (hn : n + 63 < 2^64) :
    k2ThresholdBits n E p w = chunkAt (n + 63) E p w := by
  unfold k2ThresholdBits chunkAt
  rw [show (n + 63 + 2 * 2^64 - p - w) % 2^64 = n + 63 - p - w by omega]
  simp only [shr_eq, shl_eq, one_mul, and_mask]
  split_ifs with hs
  · have : E / 2^(n + 63 - p - w) = 0 :=
      Nat.div_eq_of_lt (lt_of_lt_of_le hE (Nat.pow_le_pow_right (by norm_num) hs))
    rw [this, Nat.zero_mod]
  · rfl

/-! ### `k2_pow2_neg` -/

/-- `K2_POW2_CHUNK_HOST[t][d]`, `t` 0-based (the transcribed table `pow2Chunk`). -/
def chunkWord (t d : Nat) : Nat := (pow2Chunk.getD t []).getD d 0

/-- One iteration of the loop of `k2_pow2_neg` (0-based `t`). The product is the
    `unsigned __int128` of `k2_mul_wide` and `acc = hi`. -/
def k2Pow2NegStep (r48 acc t : Nat) : Nat :=
  let d := (r48 >>> (48 - 4 * (t + 1))) % 2^32 &&& 0xF
  if d ≠ 0 then (acc * chunkWord t d) >>> 64 else acc

/-- The accumulator of `k2_pow2_neg` after the iterations `t = 0, ..., n-1`. -/
def k2Pow2NegLoop (r48 : Nat) : Nat → Nat
  | 0 => 2^63
  | n+1 => k2Pow2NegStep r48 (k2Pow2NegLoop r48 n) n

/-- `k2_pow2_neg(r48)`: the loop over `t < K2_CHUNKS = 12`. -/
def k2Pow2Neg (r48 : Nat) : Nat := k2Pow2NegLoop r48 12

theorem k2Pow2NegStep_eq (r acc t : Nat) :
    k2Pow2NegStep r acc t = pow2NegStep r acc (t + 1) := by
  have hd : (r >>> (48 - 4 * (t + 1))) % 2^32 &&& 0xF = digit r (t + 1) := by
    rw [show (0xF : Nat) = 2^4 - 1 by norm_num, and_mask, shr_eq,
      Nat.mod_mod_of_dvd _ (by norm_num), digit]
    rfl
  unfold k2Pow2NegStep pow2NegStep
  simp only []
  rw [hd]
  by_cases h : digit r (t + 1) = 0
  · simp [h]
  · simp only [h, ne_eq, not_false_eq_true, ↓reduceIte, shr_eq]
    rfl

theorem k2Pow2Neg_upTo (r : Nat) : ∀ n, k2Pow2NegLoop r n = pow2NegUpTo r n
  | 0 => by rw [k2Pow2NegLoop, pow2NegUpTo]
  | n+1 => by rw [k2Pow2NegLoop, pow2NegUpTo, k2Pow2Neg_upTo r n, k2Pow2NegStep_eq]

/-- **`k2_pow2_neg` computes `pow2Neg`.** -/
theorem k2Pow2Neg_eq (r : Nat) : k2Pow2Neg r = pow2Neg r := k2Pow2Neg_upTo r 12

/-- The accumulator never exceeds `2^63`, so it is a `uint64_t` and every
    product `acc * C[t][d]` fits the 128-bit `k2_mul_wide` (`k2Pow2Neg_mul_lt`). -/
theorem pow2NegUpTo_le (r : Nat) : ∀ t, t ≤ 12 → pow2NegUpTo r t ≤ 2^63
  | 0, _ => le_rfl
  | t+1, ht => by
    have ih := pow2NegUpTo_le r t (by omega)
    simp only [pow2NegUpTo, pow2NegStep]
    split_ifs with h
    · exact ih
    · have hd : digit r (t + 1) < 16 := Nat.mod_lt _ (by norm_num)
      have hc := chunk_lt (t + 1) (digit r (t + 1)) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
      calc pow2NegUpTo r t * chunk (t + 1) (digit r (t + 1)) / 2^64
          ≤ pow2NegUpTo r t * 2^64 / 2^64 :=
            Nat.div_le_div_right (Nat.mul_le_mul_left _ hc.le)
        _ = pow2NegUpTo r t := by simp
        _ ≤ 2^63 := ih

theorem pow2Neg_le (r : Nat) : pow2Neg r ≤ 2^63 := pow2NegUpTo_le r 12 le_rfl

/-- Every product in `k2_pow2_neg` fits 128 bits. -/
theorem k2Pow2Neg_mul_lt (r : Nat) (t : Nat) (ht : t < 12) (d : Nat) (hd : 1 ≤ d ∧ d ≤ 15) :
    pow2NegUpTo r t * chunkWord t d < 2^128 := by
  have h1 := pow2NegUpTo_le r t ht.le
  have h2 : chunkWord t d < 2^64 := chunk_lt (t + 1) d ⟨by omega, by omega⟩ hd
  calc pow2NegUpTo r t * chunkWord t d < 2^63 * 2^64 :=
        Nat.mul_lt_mul_of_le_of_lt h1 h2 (by positivity)
    _ ≤ 2^128 := by norm_num

/-! ### `k2_exponent` -/

/-- A 64-bit add with the carry detected as `sum < a` (`k2_exponent`). -/
theorem carry_add_lt_left (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    (a + b) % 2^64 < 2^64 ∧ (if (a + b) % 2^64 < a then 1 else 0) ≤ 1 ∧
      (a + b) % 2^64 + 2^64 * (if (a + b) % 2^64 < a then 1 else 0) = a + b := by
  split_ifs <;> omega

/-- The same, the carry detected as `sum < b`. -/
theorem carry_add_lt_right (a b : Nat) (ha : a < 2^64) (hb : b < 2^64) :
    (a + b) % 2^64 < 2^64 ∧ (if (a + b) % 2^64 < b then 1 else 0) ≤ 1 ∧
      (a + b) % 2^64 + 2^64 * (if (a + b) % 2^64 < b then 1 else 0) = a + b := by
  split_ifs <;> omega

/-- The last step of `k2_exponent`: the 128-bit `x = ash + c2` and its split
    `n = x >> 48`, `r48 = x mod 2^48`. -/
theorem exponent_words (ashlo c2 ashhi : Nat) (h1 : ashlo < 2^64) (h2 : c2 < 2^64) (h3 : ashhi < 2^3) :
    ((ashlo + c2) % 2^64 / 2^48 |||
        (ashhi + if (ashlo + c2) % 2^64 < c2 then 1 else 0) % 2^64 * 2^16 % 2^64,
      (ashlo + c2) % 2^64 % 2^48) =
    ((ashhi * 2^64 + ashlo + c2) / 2^48, (ashhi * 2^64 + ashlo + c2) % 2^48) := by
  obtain ⟨x1, x2, x3⟩ := carry_add_lt_right ashlo c2 h1 h2
  generalize (ashlo + c2) % 2^64 = xlo at *
  generalize (if xlo < c2 then 1 else 0) = k at *
  rw [Nat.mod_eq_of_lt (show ashhi + k < 2^64 by omega),
    Nat.mod_eq_of_lt (show (ashhi + k) * 2^16 < 2^64 by omega), or_mul_pow_eq_add _ _ 16 (by omega)]
  simp only [Prod.mk.injEq]
  constructor <;> omega

/-- `k2_exponent(k, m)`, every `uint64_t` operation reduced `% 2^64`; the two
    `k2_mul_wide` products are `(x*y) / 2^64` and `(x*y) % 2^64`. -/
def k2Exponent (k m : Nat) : Nat × Nat :=
  let A := (2 * k % 2^64) * m
  let a_hi := A / 2^64
  let a_lo := A % 2^64
  let ash_lo := (a_lo >>> 12) ||| (a_hi <<< 52) % 2^64
  let ash_hi := a_hi >>> 12
  let frac12 := a_lo &&& 0xFFF
  let s_hi := m * m / 2^64
  let s_lo := m * m % 2^64
  let n2_lo := (s_lo + (frac12 <<< 60) % 2^64) % 2^64
  let n2_hi := (s_hi + (frac12 >>> 4) + (if n2_lo < s_lo then 1 else 0)) % 2^64
  let c_lo := (n2_lo + (2^64 - 1)) % 2^64
  let c_hi := (n2_hi + 0xFF + (if c_lo < n2_lo then 1 else 0)) % 2^64
  let c2 := c_hi >>> 8
  let x_lo := (ash_lo + c2) % 2^64
  let x_hi := (ash_hi + (if x_lo < c2 then 1 else 0)) % 2^64
  ((x_lo >>> 48) ||| (x_hi <<< 16) % 2^64, x_lo &&& (2^48 - 1))

/-- The exponent split as in the C comment: `x = A/2^12 + ceil(((A mod 2^12) 2^60 + m²) / 2^72)`. -/
theorem exponent_split (k J : Nat) :
    exponent k J = 2 * k * (J + 1) / 2^12 +
      (2 * k * (J + 1) % 2^12 * 2^60 + (J + 1) * (J + 1) + 2^72 - 1) / 2^72 := by
  unfold exponent
  simp only
  have h := Nat.div_add_mod (2 * k * (J + 1)) (2^12)
  generalize 2 * k * (J + 1) / 2^12 = q at h
  generalize hr : 2 * k * (J + 1) % 2^12 = r at h
  generalize (J + 1) * (J + 1) = S
  rw [← h, show (2^12 * q + r) * 2^60 + S + 2^72 - 1 = (r * 2^60 + S + 2^72 - 1) + 2^72 * q by
    have : 0 < 2^72 := by norm_num
    rw [Nat.add_mul, show 2^12 * q * 2^60 = 2^72 * q by ring]; omega]
  rw [Nat.add_mul_div_left _ _ (by norm_num)]
  ring

/-- **`k2_exponent` computes the exact `x̂ = exponent k J`, split as
    `(x̂ / 2^48, x̂ mod 2^48)`, for `k ≤ K` and `m = J + 1 ≤ 2^60`; no `uint64_t`
    step loses a carry and every shift amount is below 64.** -/
theorem k2Exponent_eq (k J : Nat) (hk : k ≤ K) (hJ : J < 2^60) :
    k2Exponent k (J + 1) = (exponent k J / 2^48, exponent k J % 2^48) := by
  have hK : K = 185362 := rfl
  have h2k : 2 * k % 2^64 = 2 * k := Nat.mod_eq_of_lt (by omega)
  have hA : 2 * k * (J + 1) < 2^79 := by
    calc 2 * k * (J + 1) ≤ 2 * K * 2^60 := Nat.mul_le_mul (by omega) (by omega)
      _ < 2^79 := by rw [hK]; norm_num
  have hS : (J + 1) * (J + 1) ≤ 2^120 :=
    calc (J + 1) * (J + 1) ≤ 2^60 * 2^60 := Nat.mul_le_mul (by omega) (by omega)
      _ = 2^120 := by norm_num
  rw [exponent_split]
  unfold k2Exponent
  simp only [h2k, shr_eq, shl_eq, show (0xFFF : Nat) = 2^12 - 1 by norm_num, and_mask]
  generalize 2 * k * (J + 1) = A at hA ⊢
  generalize (J + 1) * (J + 1) = S at hS ⊢
  -- the `A >> 12` word pair
  have hhi : A / 2^64 * 2^52 % 2^64 = A / 2^64 % 2^12 * 2^52 := by
    rw [show (2:Nat)^64 = 2^12 * 2^52 by norm_num, Nat.mul_mod_mul_right]
  rw [hhi, or_mul_pow_eq_add _ _ 52 (by omega)]
  -- `frac12 << 60` keeps the low four bits of `frac12`
  have hfr : A % 2^64 % 2^12 * 2^60 % 2^64 = A % 2^64 % 2^12 % 2^4 * 2^60 := by
    rw [show (2:Nat)^64 = 2^4 * 2^60 by norm_num, Nat.mul_mod_mul_right]
  rw [hfr]
  -- the words of `A` and `S`
  have hA12 : A / 2^12 = A / 2^64 / 2^12 * 2^64 + (A / 2^64 % 2^12 * 2^52 + A % 2^64 / 2^12) := by
    omega
  have hAm : A % 2^12 = A % 2^64 % 2^12 := by omega
  have hah : A / 2^64 < 2^15 := by omega
  have hal : A % 2^64 < 2^64 := Nat.mod_lt _ (by norm_num)
  rw [hA12, hAm]
  generalize A / 2^64 = ah at *
  generalize A % 2^64 = al at *
  have hS1 : S = S / 2^64 * 2^64 + S % 2^64 := by omega
  have hsh : S / 2^64 < 2^57 := by omega
  have hsl : S % 2^64 < 2^64 := Nat.mod_lt _ (by norm_num)
  generalize S / 2^64 = sh at *
  generalize S % 2^64 = sl at *
  subst hS1
  have hf : al % 2^12 < 2^12 := Nat.mod_lt _ (by norm_num)
  generalize al % 2^12 = f at *
  -- N2 = A_lo 2^60 + m², low word and carry
  clear hhi hfr hA12 hAm hA h2k
  have hc1 := carry_add_lt_left sl (f % 2^4 * 2^60) hsl (by omega)
  generalize hn : (sl + f % 2^4 * 2^60) % 2^64 = n2lo at hc1 ⊢
  generalize hk1 : (if n2lo < sl then 1 else 0) = k1 at hc1 ⊢
  obtain ⟨b1, b2, b3⟩ := hc1
  rw [Nat.mod_eq_of_lt (show sh + f / 2^4 + k1 < 2^64 by omega)]
  -- N2 + 2^72 - 1
  have hd := carry_add_lt_left n2lo (2^64 - 1) b1 (by norm_num)
  generalize (n2lo + (2^64 - 1)) % 2^64 = clo at hd ⊢
  generalize (if clo < n2lo then 1 else 0) = k2 at hd ⊢
  obtain ⟨d1, d2, d3⟩ := hd
  rw [Nat.mod_eq_of_lt (show sh + f / 2^4 + k1 + 255 + k2 < 2^64 by omega)]
  -- x = A >> 12 + c2
  have hc2 : (sh + f / 2^4 + k1 + 255 + k2) / 2^8 < 2^64 := by omega
  refine (exponent_words _ _ _ (by omega) hc2 (show ah / 2^12 < 2^3 by omega)).trans ?_
  simp only [Prod.mk.injEq]
  constructor <;> omega

/-- `k2_exponent` then `k2_pow2_neg`: the native `(n, E)` is `threshold k J`. -/
theorem k2Threshold_eq (k J : Nat) (hk : k ≤ K) (hJ : J < 2^60) :
    ((k2Exponent k (J + 1)).1, k2Pow2Neg (k2Exponent k (J + 1)).2) = threshold k J := by
  rw [k2Exponent_eq k J hk hJ, k2Pow2Neg_eq]; rfl

/-- The argument ranges of the `k2_compare_v` calls, as read off the C source,
    satisfy `p + w ≤ L = n + 63`: the first with
    `p = 0`, `w = c_read ≤ 16 ≤ L`, the loop with `p < L`, `w = min(8, L - p)`. -/
theorem compare_calls_ok (n c p : Nat) (hc : c ≤ 16) :
    0 + c ≤ n + 63 ∧ (p < n + 63 → p + min 8 (n + 63 - p) ≤ n + 63) :=
  ⟨by omega, fun _ => by omega⟩

/-- `n = x̂ >> 48 < 2^22`: `n + 63 - p - w` is far from wrapping. -/
theorem threshold_n_lt (k J : Nat) (hk : k ≤ K) (hJ : J < 2^60) : (threshold k J).1 < 2^22 := by
  have hK : K = 185362 := rfl
  show exponent k J / 2^48 < 2^22
  have hA : 2 * k * (J + 1) < 2^79 := by
    calc 2 * k * (J + 1) ≤ 2 * K * 2^60 := Nat.mul_le_mul (by omega) (by omega)
      _ < 2^79 := by rw [hK]; norm_num
  have hS : (J + 1) * (J + 1) ≤ 2^120 :=
    calc (J + 1) * (J + 1) ≤ 2^60 * 2^60 := Nat.mul_le_mul (by omega) (by omega)
      _ = 2^120 := by norm_num
  rw [exponent_split]
  generalize 2 * k * (J + 1) = A at *
  generalize (J + 1) * (J + 1) = S at *
  omega

/-- The threshold bits `k2_compare_v` compares against are those of `threshold`:
    `E ≤ 2^63` is a `uint64_t`, and `s = n + 63 - p - w` does not wrap. -/
theorem k2ThresholdBits_threshold (k J p w : Nat) (hk : k ≤ K) (hJ : J < 2^60)
    (hpw : p + w ≤ (threshold k J).1 + 63) :
    k2ThresholdBits (threshold k J).1 (threshold k J).2 p w =
      chunkAt ((threshold k J).1 + 63) (threshold k J).2 p w := by
  have := threshold_n_lt k J hk hJ
  exact k2ThresholdBits_eq _ _ _ _ (lt_of_le_of_lt (pow2Neg_le _) (by norm_num)) hpw (by omega)

/-! ### `normalized_resolve` (`int64_t`) -/

/-- `normalized_resolve`: `(i_lo, i_lo == i_hi)`. `near_end` is a `uint64_t`
    cast to `int64_t`; `>>` on an `int64_t` is the arithmetic shift `>>>` of `ℤ`
    (floor division; defined so in C++20, and what every supported compiler does). -/
def normalizedResolve (R crel : ℤ) (t : Nat) (center : ℤ) (k pre depth : Nat) (neg : Bool) : ℤ × Bool :=
  let pre' := if depth > gridBits then pre >>> (depth - gridBits) else pre
  let depth' := if depth > gridBits then gridBits else depth
  let s := gridBits - depth'
  let near : ℤ := (((k <<< gridBits) + (pre' <<< s)) % 2^64 : Nat)
  let far : ℤ := near + 2^s
  let lo := if neg then center - far else center + near
  let hi := if neg then center - near else center + far
  let half : ℤ := 2^(t - 1)
  let ilo := if lo < -R then -crel else if lo ≥ R then crel else (lo + half) >>> t
  let ihi := if hi > R then crel else if hi ≤ -R then -crel else (hi + half - 1) >>> t
  (ilo, decide (ilo = ihi))

/-- `near_end`: the `uint64_t` sum does not wrap and is `2^q k + P' 2^s`. -/
theorem normalizedResolve_near (k P d : Nat) (hk : k ≤ K) (hP : P < 2^d) :
    ((k <<< gridBits) + ((if d > gridBits then P >>> (d - gridBits) else P) <<<
      (gridBits - if d > gridBits then gridBits else d))) % 2^64 =
      2^gridBits * k + P / 2^(d - gridBits) * 2^(gridBits - d) ∧
    2^gridBits * k + P / 2^(d - gridBits) * 2^(gridBits - d) < 2^61 := by
  have hK : K = 185362 := rfl
  have hk' : k * 2^42 ≤ 185362 * 2^42 := Nat.mul_le_mul_right _ (by omega)
  by_cases h : gridBits < d
  · simp only [gt_iff_lt, h, ↓reduceIte, shl_eq, shr_eq, Nat.sub_self, pow_zero, mul_one]
    rw [show gridBits - d = 0 by omega, pow_zero, mul_one]
    have : P / 2^(d - gridBits) < 2^gridBits := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add, show gridBits + (d - gridBits) = d by omega]
      exact hP
    unfold gridBits at *
    rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · ring
    · omega
  · simp only [gt_iff_lt, h, ↓reduceIte, shl_eq]
    rw [show d - gridBits = 0 by omega, pow_zero, Nat.div_one]
    have : P * 2^(gridBits - d) < 2^gridBits := by
      calc P * 2^(gridBits - d) < 2^d * 2^(gridBits - d) := Nat.mul_lt_mul_of_pos_right hP (by positivity)
        _ = 2^gridBits := by rw [← pow_add]; congr 1; omega
    unfold gridBits at *
    rw [Nat.mod_eq_of_lt (by omega)]
    constructor
    · ring
    · omega

/-- **`normalized_resolve` computes `resolveIndex`** with `clip_release = rnEven R t`,
    for `k ≤ K` and a prefix `P < 2^d`. -/
theorem normalizedResolve_eq (R : ℤ) (t : Nat) (C : ℤ) (k P d : Nat) (neg : Bool) (hk : k ≤ K)
    (hP : P < 2^d) :
    resolveIndex R t C k P d neg =
      if (normalizedResolve R (rnEven R t) t C k P d neg).2 then some (normalizedResolve R (rnEven R t) t C k P d neg).1
      else none := by
  have hn := (normalizedResolve_near k P d hk hP).1
  unfold resolveIndex normalizedResolve clipLo clipHi resolveRange
  simp only
  have hs : (gridBits - if d > gridBits then gridBits else d) = gridBits - d := by
    split_ifs <;> omega
  rw [hn, hs, Int.shiftRight_eq_div_pow, Int.shiftRight_eq_div_pow]
  cases neg <;> simp only [ge_iff_le, gt_iff_lt, decide_eq_true_eq, Nat.cast_pow, Nat.cast_ofNat,
    Nat.cast_add, Nat.cast_mul, add_assoc,
    Bool.false_eq_true, ↓reduceIte]

/-- **No `int64_t` overflow in `normalized_resolve`.** Under the profile support
    condition `2R ≤ 2^q K` and a clamped center `|C| ≤ R`, every signed value it
    forms -- `near_end`, `far_end`, `center ± near_end/far_end`, `half` and the
    rounding sums `lo + half`, `hi + half - 1` on the unclipped branches (where
    `-R ≤ lo < R`, `-R < hi ≤ R`) -- has magnitude below `2^62`; every shift
    amount (`s ≤ 42`, `t ≤ 41`, `t - 1`) is below 64. -/
theorem normalizedResolve_in_range (R C : ℤ) (t k P d : Nat) (hk : k ≤ K) (hP : P < 2^d)
    (hRK : 2 * R ≤ 2^gridBits * K) (hC : -R ≤ C ∧ C ≤ R) (ht : 1 ≤ t ∧ t ≤ 41) :
    let near : ℤ := 2^gridBits * k + (P / 2^(d - gridBits) : Nat) * 2^(gridBits - d)
    let far : ℤ := near + 2^(gridBits - d)
    0 ≤ near ∧ far < 2^62 ∧ |C| + far < 2^62 ∧ R + 2^(t - 1) < 2^62 ∧
      (∀ lo : ℤ, -R ≤ lo → lo < R → |lo + 2^(t - 1)| < 2^62) ∧
      (∀ hi : ℤ, -R < hi → hi ≤ R → |hi + 2^(t - 1) - 1| < 2^62) ∧
      gridBits - d ≤ 42 ∧ t - 1 < 64 := by
  have hK : K = 185362 := rfl
  have hn := (normalizedResolve_near k P d hk hP).2
  have hnc : ((2^gridBits * k + P / 2^(d - gridBits) * 2^(gridBits - d) : Nat) : ℤ) < 2^61 := by
    exact_mod_cast hn
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] at hnc
  have hs : (2:ℤ)^(gridBits - d) ≤ 2^42 := pow_le_pow_right₀ (by norm_num) (by unfold gridBits; omega)
  have hh : (2:ℤ)^(t - 1) ≤ 2^40 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hR : R ≤ 2^59 := by unfold gridBits at hRK; rw [hK] at hRK; norm_num at hRK; omega
  have hCa : |C| ≤ R := abs_le.mpr ⟨by linarith, hC.2⟩
  simp only
  have hh0 : (0:ℤ) < 2^(t - 1) := by positivity
  refine ⟨by positivity, by linarith, by linarith, by linarith, fun lo h1 h2 => ?_, fun hi h1 h2 => ?_,
    by unfold gridBits; omega, by omega⟩
  · rw [abs_lt]; constructor <;> linarith
  · rw [abs_lt]; constructor <;> linarith

/-- The profile's `clip_release`: `c = (R + half) >> t`, then ties to even
    (`(R + half) & (2^t - 1) == 0` and `c & 1`; `R + half ≥ 0`, so the mask is the
    remainder and `c & 1` is `c % 2`). -/
def clipRelease (R : ℤ) (t : Nat) : ℤ :=
  let c := (R + 2^(t - 1)) >>> t
  if (R + 2^(t - 1)) % 2^t = 0 ∧ c % 2 = 1 then c - 1 else c

/-- **`clip_release = rnEven R t`**, the value `normalized_resolve` is given. -/
theorem clipRelease_eq (R : ℤ) (t : Nat) (hR : 0 ≤ R) (ht : 1 ≤ t) :
    clipRelease R t = rnEven R t := by
  unfold clipRelease rnEven
  simp only
  rw [Int.shiftRight_eq_div_pow]
  push_cast
  have hT : (2:ℤ)^t = 2 * 2^(t - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpos : (0:ℤ) < 2^(t - 1) := by positivity
  rw [hT]
  generalize (2:ℤ)^(t - 1) = h at *
  have hq := Int.emod_add_mul_ediv R (2 * h)
  have hr0 := Int.emod_nonneg R (show 2 * h ≠ 0 by omega)
  have hr1 := Int.emod_lt_of_pos R (show 0 < 2 * h by omega)
  generalize R / (2 * h) = q at *
  generalize R % (2 * h) = r at *
  subst hq
  by_cases h1 : r + h < 2 * h
  · have e : (r + 2 * h * q + h) / (2 * h) = q ∧ (r + 2 * h * q + h) % (2 * h) = r + h :=
      (Int.ediv_emod_unique (by omega)).2 ⟨by ring, by omega, by omega⟩
    rw [e.1, e.2]
    split_ifs <;> omega
  · have e : (r + 2 * h * q + h) / (2 * h) = q + 1 ∧ (r + 2 * h * q + h) % (2 * h) = r + h - 2 * h :=
      (Int.ediv_emod_unique (by omega)).2 ⟨by ring, by omega, by omega⟩
    rw [e.1, e.2]
    split_ifs <;> omega

/-! ### `normalized_index_to_f32`: the sticky normalization (Lemma 6.4) -/

/-- `Q | (c ? 1 : 0)`: sets bit 0. -/
theorem or_bit (Q : Nat) (c : Prop) [Decidable c] :
    Q ||| (if c then 1 else 0) = Q + (if c ∧ Q % 2 = 0 then 1 else 0) := by
  have hQ : Q = Q / 2 * 2^1 + Q % 2 := by omega
  by_cases hc : c
  · simp only [hc, ↓reduceIte, true_and]
    by_cases h : Q % 2 = 0
    · rw [hQ, h, add_zero, mul_pow_or_eq_add _ 1 1 (by norm_num)]; simp
    · have h1 : Q % 2 = 1 := by omega
      rw [hQ, h1, mul_pow_or_eq_add _ 1 1 (by norm_num) |>.symm, Nat.lor_assoc, Nat.or_self,
        mul_pow_or_eq_add _ 1 1 (by norm_num)]
      simp
  · simp [hc]

/-- The rounding decision of `round24` is unchanged by jamming the bits below
    the round position into one sticky bit. `a` is the 40-bit remainder of the
    top 64 bits `Q`, `l` the `sh` discarded bits, `S = 2^sh ≥ 2`. -/
theorem sticky_cmp (a l S : Nat) (ha : a < 2^40) (hl : l < S) (hSe : S % 2 = 0)
    (odd : Prop) :
    (2^39 < a + (if l ≠ 0 ∧ a % 2 = 0 then 1 else 0) ∨
        (a + (if l ≠ 0 ∧ a % 2 = 0 then 1 else 0) = 2^39 ∧ odd)) ↔
      (2^39 * S < a * S + l ∨ (a * S + l = 2^39 * S ∧ odd)) := by
  by_cases hl0 : l = 0
  · subst hl0
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, add_zero]
    constructor
    · rintro (h | ⟨h, ho⟩)
      · exact Or.inl (Nat.mul_lt_mul_of_pos_right h (by omega))
      · exact Or.inr ⟨by rw [h], ho⟩
    · rintro (h | ⟨h, ho⟩)
      · exact Or.inl (Nat.lt_of_mul_lt_mul_right h)
      · exact Or.inr ⟨Nat.eq_of_mul_eq_mul_right (by omega) h, ho⟩
  · have hne : ∀ x, a * S + l ≠ x * S := by
      intro x hx
      have h1 : (a * S + l) % S = l := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]
      rw [hx, Nat.mul_mod_left] at h1
      omega
    have key : 2^39 * S < a * S + l ↔ 2^39 ≤ a := by
      constructor
      · intro h
        by_contra hc
        have : (a + 1) * S ≤ 2^39 * S := Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at this
        omega
      · intro h
        have : 2^39 * S ≤ a * S := Nat.mul_le_mul_right _ h
        omega
    rw [key]
    constructor
    · rintro (h | ⟨h, -⟩)
      · split_ifs at h <;> omega
      · exfalso; split_ifs at h <;> omega
    · rintro (h | ⟨h, -⟩)
      · left; split_ifs <;> omega
      · exact absurd h (hne _)

/-- **Lemma 6.4 (sticky rounding).** For `2^(63+sh) ≤ P < 2^(64+sh)`, the top
    64 bits `Q = P >> sh` with the discarded bits jammed into bit 0 round to the
    same 24-bit significand as `P`, at an exponent `sh` lower. -/
theorem round24_sticky (P sh : Nat) (hsh : 1 ≤ sh) (hP : 2^(63 + sh) ≤ P ∧ P < 2^(64 + sh)) :
    round24 (P / 2^sh + (if ¬ P % 2^sh = 0 ∧ P / 2^sh % 2 = 0 then 1 else 0)) =
      ((round24 P).1, (round24 P).2 - sh) := by
  have hS2 : 2 ≤ 2^sh := by
    calc 2 = 2^1 := rfl
      _ ≤ 2^sh := Nat.pow_le_pow_right (by norm_num) hsh
  have hSe : 2^sh % 2 = 0 := by
    obtain ⟨u, rfl⟩ : ∃ u, sh = u + 1 := ⟨sh - 1, by omega⟩
    rw [pow_succ]; simp
  have hQd := Nat.div_add_mod P (2^sh)
  have hl := Nat.mod_lt P (show 0 < 2^sh by omega)
  have hQ1 : 2^63 ≤ P / 2^sh := by
    rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]; exact hP.1
  have hQ2 : P / 2^sh < 2^64 := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hP.2
  have hdiv : P / 2^(40 + sh) = P / 2^sh / 2^40 := by
    rw [Nat.div_div_eq_div_mul, ← pow_add, Nat.add_comm 40]
  have hmod : P % 2^(40 + sh) = P / 2^sh % 2^40 * 2^sh + P % 2^sh := by
    rw [Nat.add_comm 40, pow_add, Nat.mod_mul]; ring
  have hhalf : 2^(40 + sh - 1) = 2^39 * 2^sh := by
    rw [← pow_add]; congr 1; omega
  have hlogP : Nat.log2 P = 63 + sh :=
    (Nat.log2_eq_iff (Nat.ne_of_gt (lt_of_lt_of_le (by positivity) hP.1))).2
      ⟨hP.1, by rw [show 63 + sh + 1 = 64 + sh by omega]; exact hP.2⟩
  have ha2 : P / 2^sh % 2^40 % 2 = P / 2^sh % 2 := Nat.mod_mod_of_dvd _ (by norm_num)
  generalize hQ : P / 2^sh = Q at *
  generalize hL : P % 2^sh = l at *
  generalize hSS : 2^sh = S at *
  have hcmp := sticky_cmp (Q % 2^40) l S (Nat.mod_lt _ (by norm_num)) hl hSe (Q / 2^40 % 2 = 1)
  rw [ha2] at hcmp
  have hδ : (if ¬ l = 0 ∧ Q % 2 = 0 then 1 else 0) = 0 ∨
      ((if ¬ l = 0 ∧ Q % 2 = 0 then 1 else 0) = 1 ∧ Q % 2 = 0) := by
    split_ifs with h
    · exact Or.inr ⟨rfl, h.2⟩
    · exact Or.inl rfl
  generalize (if ¬ l = 0 ∧ Q % 2 = 0 then 1 else 0) = δ at *
  have hv1 : Q + δ < 2^64 := by omega
  have hv0 : 2^63 ≤ Q + δ := by omega
  have hlogv : Nat.log2 (Q + δ) = 63 := (Nat.log2_eq_iff (by omega)).2 ⟨hv0, hv1⟩
  have hvd : (Q + δ) / 2^(64 - 24) = Q / 2^40 := by
    rcases hδ with h | ⟨h, h'⟩ <;> subst h <;> omega
  have hvm : (Q + δ) % 2^(64 - 24) = Q % 2^40 + δ := by
    rcases hδ with h | ⟨h, h'⟩ <;> subst h <;> omega
  unfold round24
  simp only []
  rw [hlogv, hlogP, ite_eq_right (show ¬ (63 + 1 ≤ 24) by omega), ite_eq_right (show ¬ (63 + sh + 1 ≤ 24) by omega),
    show 63 + 1 - 24 = 64 - 24 from rfl, show 63 + sh + 1 - 24 = 40 + sh by omega, hvd, hvm, hdiv, hmod,
    hhalf]
  rw [show (2:Nat)^(64 - 24 - 1) = 2^39 from rfl]
  by_cases hc : 2^39 < Q % 2^40 + δ ∨ (Q % 2^40 + δ = 2^39 ∧ Q / 2^40 % 2 = 1)
  · have hc' := hcmp.1 hc
    rw [ite_eq_left hc, ite_eq_left hc']
    split_ifs <;> simp only [Prod.mk.injEq] <;> push_cast <;> constructor <;> first | trivial | ring
  · have hc' : ¬ _ := fun h => hc (hcmp.2 h)
    rw [ite_eq_right hc, ite_eq_right hc']
    split_ifs <;> simp only [Prod.mk.injEq] <;> push_cast <;> constructor <;> first | trivial | ring

/-- The range of `round24`: a 24-bit significand and an exponent `log2 m` or `log2 m + 1`. -/
theorem round24_range (m : Nat) (hm : 0 < m) :
    2^23 ≤ (round24 m).1 ∧ (round24 m).1 < 2^24 ∧
      (Nat.log2 m : ℤ) ≤ (round24 m).2 ∧ (round24 m).2 ≤ Nat.log2 m + 1 := by
  have h1 := Nat.log2_self_le (Nat.ne_of_gt hm)
  have h2 := Nat.lt_log2_self (n := m)
  unfold round24
  simp only []
  generalize Nat.log2 m = L at *
  by_cases hb : L + 1 ≤ 24
  · rw [ite_eq_left hb]
    refine ⟨?_, ?_, by push_cast; omega, by push_cast; omega⟩
    · calc 2^23 = 2^L * 2^(24 - (L + 1)) := by rw [← pow_add]; congr 1; omega
        _ ≤ m * 2^(24 - (L + 1)) := Nat.mul_le_mul_right _ h1
    · calc m * 2^(24 - (L + 1)) < 2^(L + 1) * 2^(24 - (L + 1)) :=
            Nat.mul_lt_mul_of_pos_right h2 (by positivity)
        _ = 2^24 := by rw [← pow_add]; congr 1; omega
  · rw [ite_eq_right hb]
    have hq0 : 2^23 ≤ m / 2^(L + 1 - 24) := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) (by omega)) h1
    have hq1 : m / 2^(L + 1 - 24) < 2^24 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]
      exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by norm_num) (by omega))
    generalize m / 2^(L + 1 - 24) = q0 at *
    generalize m % 2^(L + 1 - 24) = r0 at *
    split_ifs <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> push_cast <;> omega

/-- `clz64(x)` (`__builtin_clzll`/`__clzll`, 64 for zero). -/
def clz64 (x : Nat) : Nat := if x = 0 then 64 else 63 - Nat.log2 x

/-- The bits of the IEEE binary32 nearest (ties to even) to `0 < v < 2^64`:
    biased exponent `e + 127` and significand `q`, `(q, e) = round24 v`. -/
def rnF32Bits (v : Nat) : Nat := ((round24 v).2.toNat + 127) * 2^23 + ((round24 v).1 - 2^23)

/-- The normalization of the 128-bit product `P = hi 2^64 + lo` of
    `normalized_index_to_f32`: `(v, shift)`. -/
def normalizeWord (P : Nat) : Nat × Nat :=
  let hi := P / 2^64
  let lo := P % 2^64
  if hi ≠ 0 then
    let sh := 64 - clz64 hi
    ((hi <<< (64 - sh)) % 2^64 ||| (lo >>> sh) ||| (if lo &&& ((1 <<< sh) - 1) ≠ 0 then 1 else 0), sh)
  else (lo, 0)

/-- `normalized_index_to_f32(np, index, &out)`: the binary32 bits, or `none`
    (return false). `mag` is `|index|` (`(uint64_t)0 - (uint64_t)index` for
    `-2^63 < index < 0`); `cvt` is `f32_to_bits((float)v)`, the hardware
    conversion; the `uint32_t` arithmetic of `scaled` is mod `2^32`. -/
def normalizedIndexToF32 (cvt : Nat → Nat) (ma : Nat) (outExp : ℤ) (I : ℤ) : Option Nat :=
  if I = 0 then some 0 else
  let mag := I.natAbs
  let vs := normalizeWord (mag * ma)
  let bits := cvt vs.1
  let scale : ℤ := outExp + vs.2
  let biased : ℤ := ((bits >>> 23) &&& 0xFF : Nat) + scale
  if biased < 1 ∨ biased > 254 then none
  else
    let scaled : ℤ := (bits + scale * 2^23) % 2^32
    some (if I < 0 then scaled.toNat ||| 0x80000000 else scaled.toNat)

/-- The normalized word `v` and shift of `normalized_index_to_f32` round like the
    exact product: `round24 v = (q, e - shift)` for `(q, e) = round24 P`. -/
theorem normalizeWord_round24 (P : Nat) (hP0 : 0 < P) (hP : P < 2^87) :
    0 < (normalizeWord P).1 ∧ (normalizeWord P).1 < 2^64 ∧
      round24 (normalizeWord P).1 = ((round24 P).1, (round24 P).2 - (normalizeWord P).2) := by
  unfold normalizeWord
  simp only []
  by_cases hhi : P / 2^64 = 0
  · simp only [hhi, ne_eq, not_true_eq_false, ↓reduceIte, Nat.cast_zero, sub_zero]
    have : P < 2^64 := by omega
    rw [Nat.mod_eq_of_lt this]
    exact ⟨hP0, this, rfl⟩
  · simp only [hhi, ne_eq, not_false_eq_true, ↓reduceIte]
    have hL1 := Nat.log2_self_le hhi
    have hL2 := Nat.lt_log2_self (n := P / 2^64)
    have hhi23 : P / 2^64 < 2^23 := by omega
    have hL : Nat.log2 (P / 2^64) < 23 := (Nat.log2_lt hhi).2 hhi23
    have hsh : 64 - clz64 (P / 2^64) = Nat.log2 (P / 2^64) + 1 := by
      unfold clz64; rw [ite_eq_right hhi]; omega
    rw [hsh]
    generalize hLd : Nat.log2 (P / 2^64) = L at *
    simp only [shl_eq, shr_eq, one_mul, and_mask]
    -- the top word and the low word
    have hS : 2^64 = 2^(L + 1) * 2^(64 - (L + 1)) := by rw [← pow_add]; congr 1; omega
    have htop : P / 2^64 * 2^(64 - (L + 1)) < 2^64 :=
      calc P / 2^64 * 2^(64 - (L + 1)) < 2^(L + 1) * 2^(64 - (L + 1)) :=
            Nat.mul_lt_mul_of_pos_right hL2 (by positivity)
        _ = 2^64 := hS.symm
    have hlo : P % 2^64 / 2^(L + 1) < 2^(64 - (L + 1)) := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, ← hS]; exact Nat.mod_lt _ (by norm_num)
    have hQ : P / 2^64 * 2^(64 - (L + 1)) + P % 2^64 / 2^(L + 1) = P / 2^(L + 1) := by
      have e : P = 2^(L + 1) * (P / 2^64 * 2^(64 - (L + 1))) + P % 2^64 := by
        have hP' := Nat.div_add_mod P (2^64)
        rw [Nat.mul_comm, Nat.mul_assoc, ← pow_add, show 64 - (L + 1) + (L + 1) = 64 by omega]
        omega
      conv_rhs => rw [e]
      rw [Nat.mul_add_div (by positivity)]
    have hmod : P % 2^64 % 2^(L + 1) = P % 2^(L + 1) :=
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))
    rw [Nat.mod_eq_of_lt htop, mul_pow_or_eq_add _ _ _ hlo, hQ, hmod, or_bit]
    have hb1 : 2^(63 + (L + 1)) ≤ P := by
      have : 2^(63 + (L + 1)) = 2^L * 2^64 := by rw [← pow_add]; congr 1; omega
      rw [this]
      calc 2^L * 2^64 ≤ P / 2^64 * 2^64 := Nat.mul_le_mul_right _ hL1
        _ ≤ P := Nat.div_mul_le_self _ _
    have hb2 : P < 2^(64 + (L + 1)) := by
      have : 2^(64 + (L + 1)) = 2^(L + 1) * 2^64 := by rw [← pow_add]; congr 1; omega
      rw [this]
      have := Nat.lt_mul_of_div_lt hL2 (show 0 < 2^64 by positivity)
      exact this
    have hst := round24_sticky P (L + 1) (by omega) ⟨hb1, hb2⟩
    have hQ1 : 2^63 ≤ P / 2^(L + 1) := by
      rw [Nat.le_div_iff_mul_le (by positivity), ← pow_add]; exact hb1
    have hQ2 : P / 2^(L + 1) < 2^64 := by
      rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add]; exact hb2
    refine ⟨by omega, ?_, by rw [hst]⟩
    split_ifs with h
    · omega
    · omega

/-- **`normalized_index_to_f32` computes `encodeF32`**, for a 24-bit `m_a`,
    `|index| < 2^63`, and `(float)v` the IEEE binary32 nearest to `v`
    (`hcvt`, the one hardware assumption). -/
theorem normalizedIndexToF32_eq (cvt : Nat → Nat) (hcvt : ∀ v, 0 < v → v < 2^64 → cvt v = rnF32Bits v)
    (ma : Nat) (hma : 2^23 ≤ ma ∧ ma < 2^24) (s : ℤ) (I : ℤ) (hI : I.natAbs < 2^63) :
    normalizedIndexToF32 cvt ma s I = (encodeF32 ma s I).map UInt32.toNat := by
  unfold normalizedIndexToF32 encodeF32
  by_cases hI0 : I = 0
  · simp [hI0]
  rw [ite_eq_right hI0, ite_eq_right hI0]
  simp only []
  have hm0 : 0 < I.natAbs := Int.natAbs_pos.2 hI0
  have hP0 : 0 < I.natAbs * ma := Nat.mul_pos hm0 (by omega)
  have hP : I.natAbs * ma < 2^87 :=
    calc I.natAbs * ma < 2^63 * 2^24 := Nat.mul_lt_mul'' hI hma.2
      _ = 2^87 := by norm_num
  obtain ⟨v0, v1, vr⟩ := normalizeWord_round24 _ hP0 hP
  have hvr := round24_range _ v0
  have hlv : Nat.log2 (normalizeWord (I.natAbs * ma)).1 < 64 := (Nat.log2_lt (by omega)).2 v1
  rw [hcvt _ v0 v1, Nat.mul_comm ma]
  unfold rnF32Bits
  rw [vr] at hvr ⊢
  generalize normalizeWord (I.natAbs * ma) = vs at *
  obtain ⟨q1, q2, e1, e2⟩ := hvr
  simp only [] at q1 q2 e1 e2 ⊢
  generalize round24 (I.natAbs * ma) = r at *
  obtain ⟨q, e⟩ := r
  simp only [] at q1 q2 e1 e2 ⊢
  have he0 : 0 ≤ e - vs.2 := by omega
  have hbits : (((e - vs.2).toNat + 127) * 2^23 + (q - 2^23)) >>> 23 &&& 0xFF = (e - vs.2).toNat + 127 := by
    rw [shr_eq, show (0xFF : Nat) = 2^8 - 1 by norm_num, and_mask]
    omega
  rw [hbits]
  have hb : (((e - vs.2).toNat + 127 : Nat) : ℤ) + (s + vs.2) = e + s + 127 := by
    push_cast; rw [Int.toNat_of_nonneg he0]; ring
  rw [hb]
  have hm : q - 2^23 < 2^23 := by omega
  generalize q - 2^23 = m at *
  have hX : ((((e - vs.2).toNat + 127) * 2^23 + m : Nat) : ℤ) + (s + vs.2) * 2^23 =
      (e + s + 127) * 2^23 + (m : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow, Int.toNat_of_nonneg he0]
    ring
  have hT : ∀ B : ℤ, 0 ≤ B → (B * 2^23 + (m : ℤ)).toNat = B.toNat * 2^23 + m := by
    intro B hB; omega
  simp only [gt_iff_lt]
  split_ifs with h1 hneg
  · rfl
  all_goals
    rw [Option.map_some, Option.some_inj, hX, Int.emod_eq_of_lt (by omega) (by omega),
      UInt32.toNat_ofNat', hT _ (by omega)]
  · have hlt : (e + s + 127).toNat * 2^23 + m < 2^31 := by omega
    rw [show (0x80000000 : Nat) = 1 * 2^31 by norm_num, or_mul_pow_eq_add _ _ _ hlt]
    omega
  · omega
