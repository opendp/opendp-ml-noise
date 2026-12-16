module

public import OpenDP.Transformations.NativeProduct
public import OpenDPKernels.Mechanism.Measurement
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.StandardModel
public meta import Mathlib.Tactic.Linarith
public meta import Mathlib.Tactic.Positivity

@[expose] public section

/-! Binary64 center alignment of the mechanism (PRIVACY.md 1.2, section 3).

Per coordinate: `m = clamp(μ, -clip, clip)` (exact), `x = fl(m r̂)` (one
native binary64 product), `C0 = RN_even(x)`. The clamp to `[-R, R]` is done
by the integer measurement. Lemma 3.1 is proved for the native product through
FloatLib's standard model; Lemma 3.2 and the public bound `D_public` follow. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

open FloatLib.Floats.Formats.BinaryInterchange

/-- `u = 2^-53`, the binary64 unit roundoff. -/
def unitRoundoff : ℚ := 1 / 2^53

theorem unitRoundoff_nonneg : 0 ≤ unitRoundoff := by norm_num [unitRoundoff]

theorem unitRoundoff_real :
    ((unitRoundoff : ℚ) : ℝ) = Model.unitRoundoffAt FloatFormat.binary64 := by
  rw [Model.unitRoundoffAt_eq]
  norm_num [unitRoundoff,FloatFormat.binary64]

theorem underflow_real : Model.underflowErrorAt FloatFormat.binary64 = 2^(-1075 : ℤ) := by
  rw [Model.underflowErrorAt_eq]
  norm_num [FloatFormat.binary64,FloatFormat.minSubnormalExponent,FloatFormat.minNormalExponent,
    FloatFormat.exponentBias]

/-- The largest finite binary64 value, `(2^53 - 1) 2^971`. -/
def maxFinite : ℚ := (2^53 - 1) * 2^971

theorem maxFinite_real : ((maxFinite : ℚ) : ℝ) = (Model.posMaxFinite FloatFormat.binary64).toReal := by
  symm
  rw [Model.toReal_posMaxFinite_of_eq .binary64 (significand := 9007199254740991)
    (exponent := 971) (by decide) (by decide)]
  set_option exponentiation.threshold 2048 in
    norm_num [maxFinite]

/-- The clamped coordinate `min(max(μ, -clip), clip)`, selecting one of the
    three binary64 operands by exact comparison. -/
def clampFloat (clip negClip : Float) (clipq : ℚ) (mu : Float) (q : ℚ) : Float :=
  if q < -clipq then negClip else if clipq < q then clip else mu

/-- `C0 = RN_even(fl(m r̂))` of one coordinate; nonfinite inputs give 0. -/
def alignCoord (clip negClip rhat : Float) (clipq : ℚ) (mu : Float) : ℤ :=
  match decodeFloat mu with
  | none => 0
  | some q =>
    match decodeFloat (clampFloat clip negClip clipq mu q * rhat) with
    | some x => FloatLib.Numerics.roundRatEven x
    | none => 0

/-- Public alignment constants, decoded and checked at construction. -/
structure AlignParams where
  clip : Float
  negClip : Float
  rhat : Float
  clipq : ℚ
  rq : ℚ
  hclip : decodeFloat clip = some clipq
  hneg : decodeFloat negClip = some (-clipq)
  hr : decodeFloat rhat = some rq
  hclip0 : 0 ≤ clipq
  hr0 : 0 < rq
  hlim : clipq * rq ≤ maxFinite

theorem clampFloat_decode (P : AlignParams) (mu : Float) (q : ℚ) (hq : decodeFloat mu = some q) :
    decodeFloat (clampFloat P.clip P.negClip P.clipq mu q) = some (max (-P.clipq) (min q P.clipq)) := by
  have := P.hclip0
  unfold clampFloat
  split_ifs with h1 h2
  · rw [P.hneg]
    congr 1
    rw [min_eq_left (by linarith),max_eq_left (by linarith)]
  · rw [P.hclip]
    congr 1
    rw [min_eq_right h2.le,max_eq_right (by linarith)]
  · rw [hq]
    congr 1
    rw [min_eq_left (not_lt.1 h2),max_eq_right (not_lt.1 h1)]

/-- The clamped input is within the clip. -/
theorem AlignParams.abs_clamp_le (P : AlignParams) (q : ℚ) :
    |((max (-P.clipq) (min q P.clipq) : ℚ) : ℝ)| ≤ P.clipq := by
  have := P.hclip0
  have h : |max (-P.clipq) (min q P.clipq)| ≤ P.clipq := by
    rw [abs_le]
    exact ⟨le_max_left _ _,max_le (by linarith) (min_le_right _ _)⟩
  exact_mod_cast h

/-- Lemma 3.1 for the native product: `|C0 - m r̂| ≤ 1/2 + u |m r̂|`, including
    gradual underflow (a product below 1/4 rounds to `C0 = 0`). -/
theorem alignCoord_error (P : AlignParams) (mu : Float) (q : ℚ) (hq : decodeFloat mu = some q) :
    |((alignCoord P.clip P.negClip P.rhat P.clipq mu : ℤ) : ℝ) -
        ((max (-P.clipq) (min q P.clipq) : ℚ) : ℝ) * P.rq| ≤
      1/2 + (unitRoundoff : ℝ) * |((max (-P.clipq) (min q P.clipq) : ℚ) : ℝ) * P.rq| := by
  set mq := max (-P.clipq) (min q P.clipq)
  set m := clampFloat P.clip P.negClip P.clipq mu q
  have hm := clampFloat_decode P mu q hq
  obtain ⟨hmf,hmr⟩ := nativeFloat_decode_real m mq hm
  obtain ⟨hrf,hrr⟩ := nativeFloat_decode_real P.rhat P.rq P.hr
  have hmq : |(mq : ℝ)| ≤ P.clipq := P.abs_clamp_le q
  have hlim : |(Numerics.ofFloat m).toReal * (Numerics.ofFloat P.rhat).toReal| ≤
      (Model.posMaxFinite FloatFormat.binary64).toReal := by
    rw [hmr,hrr,← maxFinite_real,abs_mul,abs_of_pos (by exact_mod_cast P.hr0 : (0:ℝ) < P.rq)]
    calc |(mq : ℝ)| * P.rq ≤ P.clipq * P.rq :=
          mul_le_mul_of_nonneg_right hmq (by exact_mod_cast P.hr0.le)
      _ ≤ _ := by exact_mod_cast P.hlim
  have hf : (Numerics.ofFloat (m * P.rhat)).isFinite = true := by
    rw [nativeFloatMul]
    exact (Model.mul_finite_roundAt (mode := .nearest) (by decide) hmf hrf hlim).1
  obtain ⟨x,hx,hxr⟩ := nativeFloat_decode_of_finite _ hf
  obtain ⟨δ,η,hsm,hδ,hη,hδη⟩ := Model.toReal_mul_standardModel (Numerics.ofFloat m)
    (Numerics.ofFloat P.rhat) (by decide) (by rw [← nativeFloatMul]; exact hf)
  rw [← nativeFloatMul,hxr,hmr,hrr] at hsm
  rw [← unitRoundoff_real] at hδ
  rw [underflow_real] at hη
  have hu : (unitRoundoff : ℝ) = 1/2^53 := by norm_num [unitRoundoff]
  have hη' : |η| ≤ 1/2^60 := by
    have h := hη.trans (zpow_le_zpow_right₀ one_le_two (show (-1075 : ℤ) ≤ -60 by norm_num))
    rw [zpow_neg] at h
    simpa using h
  have halign : alignCoord P.clip P.negClip P.rhat P.clipq mu = FloatLib.Numerics.roundRatEven x := by
    simp only [alignCoord,hq]
    change (match decodeFloat (m * P.rhat) with | some x => FloatLib.Numerics.roundRatEven x | none => 0) = _
    rw [hx]
  rw [halign]
  set y : ℝ := (mq : ℝ) * P.rq
  have hhalf := FloatLib.Numerics.roundRatEven_error_le_half x
  have hhalf' : |((FloatLib.Numerics.roundRatEven x : ℤ) : ℝ) - (x : ℝ)| ≤ 1/2 := by
    have h2 : ((|((FloatLib.Numerics.roundRatEven x : ℤ) : ℚ) - x| : ℚ) : ℝ) ≤ ((1/2 : ℚ) : ℝ) :=
      Rat.cast_le.2 hhalf
    rw [Rat.cast_abs,Rat.cast_sub,Rat.cast_intCast] at h2
    simpa using h2
  have hxy : |(x : ℝ) - y| ≤ |y| * |δ| + |η| := by
    rw [hsm]
    calc |y * (1 + δ) + η - y| = |y * δ + η| := by ring_nf
      _ ≤ |y * δ| + |η| := abs_add_le _ _
      _ = _ := by rw [abs_mul]
  rcases le_or_gt |y| (1/4) with hy | hy
  · -- Small product: it rounds to zero.
    have hx0 : |(x : ℝ)| < 1/2 := by
      have h1 : |y| * |δ| ≤ 1/4 * (1/2^53) := by
        apply mul_le_mul hy (hδ.trans hu.le) (abs_nonneg _) (by norm_num)
      have := abs_sub_abs_le_abs_sub (x : ℝ) y
      have : (1:ℝ)/2^60 < 1/8 := by norm_num
      linarith
    have hr0 : FloatLib.Numerics.roundRatEven x = 0 := by
      apply FloatLib.Numerics.roundRatEven_eq_of_error_lt_half
      have : |(x : ℚ)| < 1/2 := by
        have h : ((|x| : ℚ) : ℝ) < ((1/2 : ℚ) : ℝ) := by
          rw [Rat.cast_abs]
          simpa using hx0
        exact Rat.cast_lt.1 h
      simpa [abs_neg] using this
    rw [hr0]
    simp only [Int.cast_zero,zero_sub,abs_neg]
    have := abs_nonneg y
    have : 0 ≤ (unitRoundoff : ℝ) := by rw [hu]; positivity
    nlinarith
  · -- Normal range: the error is relative.
    have hrel : |(x : ℝ) - y| ≤ (unitRoundoff : ℝ) * |y| := by
      rcases mul_eq_zero.1 hδη with h | h
      · subst h
        have : (1:ℝ)/2^60 ≤ 1/2^53 * (1/4) := by norm_num
        have : (1:ℝ)/2^53 * (1/4) ≤ 1/2^53 * |y| := by gcongr
        rw [abs_zero,mul_zero,zero_add] at hxy
        rw [hu]
        linarith
      · subst h
        rw [abs_zero,add_zero] at hxy
        nlinarith [abs_nonneg y]
    calc |((FloatLib.Numerics.roundRatEven x : ℤ) : ℝ) - y|
        ≤ |((FloatLib.Numerics.roundRatEven x : ℤ) : ℝ) - x| + |(x : ℝ) - y| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

/-! ### Lemma 3.2 -/

/-- The per-coordinate alignment error `ε = 1/2 + clip (u r̂ + |r̂ - r|)` against
    the exact scale `r = 2^q / a`. -/
def alignError (P : AlignParams) (r : ℚ) : ℚ := 1/2 + P.clipq * (unitRoundoff * P.rq + |P.rq - r|)

theorem alignCoord_error_exact (P : AlignParams) (r : ℚ) (mu : Float) (q : ℚ)
    (hq : decodeFloat mu = some q) :
    |((alignCoord P.clip P.negClip P.rhat P.clipq mu : ℤ) : ℝ) -
        ((max (-P.clipq) (min q P.clipq) : ℚ) : ℝ) * r| ≤ (alignError P r : ℝ) := by
  have h := alignCoord_error P mu q hq
  set mq := max (-P.clipq) (min q P.clipq)
  have hmq : |(mq : ℝ)| ≤ P.clipq := P.abs_clamp_le q
  have hu : (0 : ℝ) ≤ unitRoundoff := by exact_mod_cast unitRoundoff_nonneg
  have hr0 : (0 : ℝ) < P.rq := by exact_mod_cast P.hr0
  have hsplit : ((alignCoord P.clip P.negClip P.rhat P.clipq mu : ℤ) : ℝ) - (mq : ℝ) * r =
      (((alignCoord P.clip P.negClip P.rhat P.clipq mu : ℤ) : ℝ) - (mq : ℝ) * P.rq) +
        (mq : ℝ) * ((P.rq : ℝ) - r) := by ring
  rw [hsplit]
  rw [abs_mul,abs_of_pos hr0] at h
  calc _ ≤ |((alignCoord P.clip P.negClip P.rhat P.clipq mu : ℤ) : ℝ) - (mq : ℝ) * P.rq| +
          |(mq : ℝ) * ((P.rq : ℝ) - r)| := abs_add_le _ _
    _ ≤ (1/2 + (unitRoundoff : ℝ) * (|(mq : ℝ)| * P.rq)) + |(mq : ℝ)| * |(P.rq : ℝ) - r| := by
        rw [abs_mul (mq : ℝ)]
        exact add_le_add h le_rfl
    _ ≤ 1/2 + (unitRoundoff : ℝ) * (P.clipq * P.rq) + P.clipq * |(P.rq : ℝ) - r| := by
        gcongr
    _ = _ := by
        unfold alignError
        push_cast
        ring

theorem clamp_lipschitz (c q q' : ℚ) :
    |max (-c) (min q c) - max (-c) (min q' c)| ≤ |q - q'| := by
  rw [abs_le]
  constructor <;> rcases abs_cases (q - q') with ⟨h1,_⟩ | ⟨h1,_⟩ <;>
    simp only [max_def,min_def] <;> split_ifs <;> linarith

theorem alignError_nonneg (P : AlignParams) (r : ℚ) : (0 : ℝ) ≤ alignError P r := by
  have := P.hclip0
  have := P.hr0
  have := unitRoundoff_nonneg
  unfold alignError
  exact_mod_cast (by positivity : (0:ℚ) ≤ 1/2 + P.clipq * (unitRoundoff * P.rq + |P.rq - r|))

/-- The per-coordinate radius in terms of the decoded values. -/
theorem floatCoordinateRadius_eq (mu mu' : Float) : floatCoordinateRadius mu mu' =
    match decodeFloat mu, decodeFloat mu' with
    | some a, some b => some |a-b|
    | none, none => if FloatCarrier.encode mu = FloatCarrier.encode mu' then some 0 else none
    | _, _ => none := by
  unfold floatCoordinateRadius floatLocationDistance floatLocation decodeFloat
  cases decodeLocation mu <;> cases decodeLocation mu' <;> rfl

/-- One coordinate: the integer difference is a scaled clamped difference plus
    at most twice the alignment error. -/
theorem coord_split (P : AlignParams) (r : ℚ) (hr : 0 ≤ r) (mu mu' : Float)
    (hc : (floatCoordinateRadius mu mu').isSome = true) :
    ∃ a : ℝ, |a| ≤ r * (floatCoordinateCost mu mu' : ℝ) ∧
      |((alignCoord P.clip P.negClip P.rhat P.clipq mu -
          alignCoord P.clip P.negClip P.rhat P.clipq mu' : ℤ) : ℝ) - a| ≤ 2 * (alignError P r : ℝ) := by
  have he0 := alignError_nonneg P r
  rw [floatCoordinateRadius_eq] at hc
  unfold floatCoordinateCost
  rw [floatCoordinateRadius_eq]
  cases hq : decodeFloat mu with
  | none =>
    cases hq' : decodeFloat mu' with
    | none =>
      refine ⟨0,by simp only [abs_zero]; split_ifs <;> simp,?_⟩
      have h1 : alignCoord P.clip P.negClip P.rhat P.clipq mu = 0 := by simp [alignCoord,hq]
      have h2 : alignCoord P.clip P.negClip P.rhat P.clipq mu' = 0 := by simp [alignCoord,hq']
      rw [h1,h2]
      simp only [sub_zero,Int.cast_zero,abs_zero]
      linarith
    | some q' => simp [hq,hq'] at hc
  | some q =>
    cases hq' : decodeFloat mu' with
    | none => simp [hq,hq'] at hc
    | some q' =>
      refine ⟨((max (-P.clipq) (min q P.clipq) - max (-P.clipq) (min q' P.clipq) : ℚ) : ℝ) * r,?_,?_⟩
      · simp only [Option.getD_some]
        rw [abs_mul,abs_of_nonneg (by exact_mod_cast hr : (0:ℝ) ≤ r),mul_comm]
        gcongr
        exact_mod_cast clamp_lipschitz P.clipq q q'
      · have h1 := alignCoord_error_exact P r mu q hq
        have h2 := alignCoord_error_exact P r mu' q' hq'
        push_cast
        calc _ = |(((alignCoord P.clip P.negClip P.rhat P.clipq mu : ℤ) : ℝ) -
                ((max (-P.clipq) (min q P.clipq) : ℚ) : ℝ) * r) -
              (((alignCoord P.clip P.negClip P.rhat P.clipq mu' : ℤ) : ℝ) -
                ((max (-P.clipq) (min q' P.clipq) : ℚ) : ℝ) * r)| := by
                congr 1
                push_cast
                ring
          _ ≤ _ := (abs_sub _ _).trans (by linarith)

theorem sum_sq_add_le (a b : Fin d → ℝ) (A B s : ℝ) (hA : 0 ≤ A) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hds : (d : ℝ) ≤ s^2) (ha : ∑ i, a i ^ 2 ≤ A^2) (hb : ∀ i, |b i| ≤ B) :
    ∑ i, (a i + b i)^2 ≤ (A + s*B)^2 := by
  have hbs : ∑ i, b i ^ 2 ≤ (s*B)^2 := by
    calc ∑ i, b i ^ 2 ≤ ∑ _i : Fin d, B^2 := Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hb i) 2
      _ = d * B^2 := by simp
      _ ≤ s^2 * B^2 := by gcongr
      _ = (s*B)^2 := by ring
  have hab : ∑ i, a i * b i ≤ A * (s*B) := by
    have h1 : (∑ i, a i * b i)^2 ≤ (A * (s*B))^2 := by
      calc _ ≤ (∑ i, a i ^ 2) * (∑ i, b i ^ 2) := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
        _ ≤ A^2 * (s*B)^2 := mul_le_mul ha hbs (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_nonneg _)
        _ = _ := by ring
    exact (abs_le_of_sq_le_sq' h1 (by positivity)).2
  have he : ∑ i, (a i + b i)^2 = ∑ i, a i ^ 2 + 2 * ∑ i, a i * b i + ∑ i, b i ^ 2 := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [he]
  nlinarith

theorem sum_zipWith_ofFn (f : A → B → ℚ) (X : Fin d → A) (Y : Fin d → B) :
    (List.zipWith f (List.ofFn X) (List.ofFn Y)).sum = ∑ i, f (X i) (Y i) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,List.zipWith_cons_cons,List.sum_cons,ih,Fin.sum_univ_succ]

/-- Lemma 3.2 in grid units: for compatible finite-cost inputs at L2 distance
    at most `Δ`, `‖C0 - C0'‖₂ ≤ r Δ + s · 2ε` whenever `s² ≥ d`. -/
theorem align_stable (P : AlignParams) (r : ℚ) (hr : 0 ≤ r) (X Y : Fin d → Float)
    (hc : ∀ i, (floatCoordinateRadius (X i) (Y i)).isSome = true)
    (Δ : ℚ) (hΔ : 0 ≤ Δ) (hcost : ∑ i, (floatCoordinateCost (X i) (Y i))^2 ≤ Δ^2)
    (s : ℚ) (hs : 0 ≤ s) (hds : (d : ℚ) ≤ s^2) :
    ∑ i, (((alignCoord P.clip P.negClip P.rhat P.clipq (X i) -
        alignCoord P.clip P.negClip P.rhat P.clipq (Y i) : ℤ) : ℝ))^2 ≤
      ((r * Δ + s * (2 * alignError P r) : ℚ) : ℝ)^2 := by
  choose a ha hb using fun i => coord_split P r hr (X i) (Y i) (hc i)
  have hsum : ∑ i, a i ^ 2 ≤ ((r : ℝ) * Δ)^2 := by
    calc ∑ i, a i ^ 2 ≤ ∑ i, ((r : ℝ) * (floatCoordinateCost (X i) (Y i) : ℝ))^2 :=
          Finset.sum_le_sum fun i _ => by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (ha i) 2
      _ = (r : ℝ)^2 * ((∑ i, (floatCoordinateCost (X i) (Y i))^2 : ℚ) : ℝ) := by
          push_cast
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ (r : ℝ)^2 * (Δ : ℝ)^2 := by
          gcongr
          exact_mod_cast hcost
      _ = _ := by ring
  have he0 : (0 : ℝ) ≤ 2 * alignError P r := by linarith [alignError_nonneg P r]
  have key := sum_sq_add_le a (fun i => (((alignCoord P.clip P.negClip P.rhat P.clipq (X i) -
      alignCoord P.clip P.negClip P.rhat P.clipq (Y i) : ℤ) : ℝ)) - a i) ((r : ℝ) * Δ)
    (2 * alignError P r) s (by positivity) he0 (by exact_mod_cast hs) (by exact_mod_cast hds) hsum hb
  simp only [add_sub_cancel] at key
  push_cast at key ⊢
  exact key

/-- Corollary 2.2: when `r̂` is within relative error `u` of `r = 2^q/a` (true of
    a correctly rounded division), the grid bound times `g = a/2^q` is at most
    `D_public = Δ + s (g + 2(2u+u²) clip)`. -/
theorem alignBound_le_public (c rq a : ℚ) (hc : 0 ≤ c) (ha : 0 < a)
    (hrr : |rq - 2^gridBits / a| ≤ unitRoundoff * (2^gridBits / a)) (Δ s : ℚ) (hs : 0 ≤ s) :
    (2^gridBits / a * Δ + s * (2 * (1/2 + c * (unitRoundoff * rq + |rq - 2^gridBits / a|)))) *
        (a / 2^gridBits) ≤
      Δ + s * (a / 2^gridBits + 2 * (2 * unitRoundoff + unitRoundoff^2) * c) := by
  set r : ℚ := 2^gridBits / a
  set g : ℚ := a / 2^gridBits
  have hrg : r * g = 1 := by simp only [r,g]; field_simp
  have hg : 0 < g := by positivity
  have hr : 0 < r := by positivity
  have hu := unitRoundoff_nonneg
  have h1 : rq ≤ r + unitRoundoff * r := by linarith [(abs_le.1 hrr).2]
  have h2 : (unitRoundoff * rq + |rq - r|) * g ≤ 2 * unitRoundoff + unitRoundoff^2 := by
    have : (unitRoundoff * rq + |rq - r|) ≤ (2 * unitRoundoff + unitRoundoff^2) * r := by
      nlinarith
    calc _ ≤ (2 * unitRoundoff + unitRoundoff^2) * r * g := by gcongr
      _ = _ := by rw [mul_assoc,hrg,mul_one]
  have : (r * Δ + s * (2 * (1/2 + c * (unitRoundoff * rq + |rq - r|)))) * g =
      Δ * (r * g) + s * (g + 2 * c * ((unitRoundoff * rq + |rq - r|) * g)) := by ring
  rw [this,hrg,mul_one]
  have h3 : 2 * c * ((unitRoundoff * rq + |rq - r|) * g) ≤
      2 * (2 * unitRoundoff + unitRoundoff^2) * c := by nlinarith
  have := mul_le_mul_of_nonneg_left (add_le_add_left h3 g) hs
  linarith

/-! ### Transformation and the end-to-end constructor -/

/-- `⌈√d⌉`. -/
def ceilSqrt (d : Nat) : Nat := if d.sqrt * d.sqrt = d then d.sqrt else d.sqrt + 1

theorem ceilSqrt_sq (d : Nat) : (d : ℚ) ≤ (ceilSqrt d : ℚ)^2 := by
  have h : d ≤ ceilSqrt d ^ 2 := by
    unfold ceilSqrt
    split_ifs with h
    · rw [sq,h]
    · have := Nat.lt_succ_sqrt d
      rw [sq]
      exact this.le
  exact_mod_cast h

/-- The public stability map: an input L2 bound `Δ` gives the grid bound
    `r Δ + ⌈√d⌉ · 2ε`. -/
def alignBound (P : AlignParams) (r : ℚ) (dim : Nat) (Δ : ℚ) : ℚ :=
  r * Δ + ceilSqrt dim * (2 * alignError P r)

theorem floatVectorCompatible_ofFn (X Y : Fin d → Float)
    (h : floatVectorCompatible (List.ofFn X) (List.ofFn Y)) (i : Fin d) :
    (floatCoordinateRadius (X i) (Y i)).isSome = true := by
  apply h
  rw [List.mem_iff_getElem]
  exact ⟨i.val,by simp,by simp⟩

/-- Center alignment (PRIVACY.md 1.2) as an OpenDP transformation from binary64
    vectors of dimension `dim` under the L2 metric to integer centers under the
    L2 metric in grid units. It rejects unless `clip` is finite and nonnegative,
    `r̂` is finite and positive with `|r̂ - 2^q/a| ≤ u 2^q/a` (a correctly rounded
    `fl(2^q/a)` passes), `clip r̂` is below the binary64 range, `a > 0`, and the
    domain fixes `size = some dim`, excludes NaN and has finite bounds, so that
    nonfinite inputs are outside the domain as in the specification. (The
    fallback value `0` for a nonfinite coordinate is unreachable for members.) -/
def makeAlignment (domain : VectorDomain (FloatDomain Float)) (dim : Nat)
    (clip rhat : Float) (a : ℚ) :
    Option (VerifiedTransformation (VectorDomain (FloatDomain Float)) (L2Distance Rat)
      (VectorDomain (IntDomain Int)) (L2Distance Rat)) :=
  match hc : decodeFloat clip, hn : decodeFloat (-clip), hr : decodeFloat rhat with
  | some c, some nc, some rq =>
    if h : nc = -c ∧ 0 ≤ c ∧ 0 < rq ∧ c * rq ≤ maxFinite ∧ 0 < a ∧
        domain.size = some dim ∧ domain.elementDomain.nan = false ∧
        |rq - 2^gridBits / a| ≤ unitRoundoff * (2^gridBits / a) ∧
        (domain.elementDomain.bounds.lower.bind decodeFloat).isSome ∧
        (domain.elementDomain.bounds.upper.bind decodeFloat).isSome then
      let P : AlignParams := ⟨clip,-clip,rhat,c,rq,hc,h.1 ▸ hn,hr,h.2.1,h.2.2.1,h.2.2.2.1⟩
      some {
        inputDomain := domain
        inputMetric := .unit
        outputDomain := { elementDomain := {}, size := some dim }
        outputMetric := .unit
        eval := fun x => x.map (alignCoord P.clip P.negClip P.rhat P.clipq)
        map := fun Δ => alignBound P (2^gridBits / a) dim Δ
        inputCompatible := h.2.2.2.2.2.2.1
        outputCompatible := True.intro
        valid := fun x hx => by
          refine ⟨?_,fun _ _ => ⟨⟨trivial,trivial⟩,⟨trivial,trivial⟩⟩⟩
          have := hx.1
          rw [h.2.2.2.2.2.1] at this
          change (x.map _).length = dim
          rw [List.length_map]
          exact this
        stable := fun (x y : List Float) (Δ : ℚ) hx _ hxy => by
          change 0 ≤ Δ ∧ x.length = y.length ∧ floatVectorCompatible x y ∧
            floatVectorCost 2 x y ≤ Δ^2 at hxy
          have hx' : x.length = dim := by
            have := hx.1
            rw [h.2.2.2.2.2.1] at this
            exact this
          have hy' : y.length = dim := hxy.2.1 ▸ hx'
          change 0 ≤ alignBound P (2^gridBits / a) dim Δ ∧ (x.map _).length = (y.map _).length ∧
            (coordinateDistance (A := ℤ) 2 (x.map (alignCoord P.clip P.negClip P.rhat P.clipq))
              (y.map (alignCoord P.clip P.negClip P.rhat P.clipq)) : Rat) ≤
              alignBound P (2^gridBits / a) dim Δ * alignBound P (2^gridBits / a) dim Δ
          have hr0 : (0 : ℚ) ≤ 2^gridBits / a := by have := h.2.2.2.2.1; positivity
          have hb0 : 0 ≤ alignBound P (2^gridBits / a) dim Δ := by
            unfold alignBound
            have := alignError_nonneg P (2^gridBits / a)
            have : (0 : ℚ) ≤ alignError P (2^gridBits / a) := by exact_mod_cast this
            have := hxy.1
            positivity
          refine ⟨hb0,by simp [hxy.2.1],?_⟩
          rw [← list_eq_ofFn x hx',← list_eq_ofFn y hy'] at hxy ⊢
          rw [List.map_ofFn,List.map_ofFn]
          have hcost := hxy.2.2.2
          unfold floatVectorCost at hcost
          rw [sum_zipWith_ofFn] at hcost
          have hs := align_stable P (2^gridBits / a) hr0 _ _
            (floatVectorCompatible_ofFn _ _ hxy.2.2.1) Δ hxy.1 hcost (ceilSqrt dim)
            (by positivity) (ceilSqrt_sq dim)
          have hd := coordinateDistance_ofFn
            (fun i : Fin dim => alignCoord P.clip P.negClip P.rhat P.clipq (x[i.val]'(hx' ▸ i.isLt)))
            (fun i : Fin dim => alignCoord P.clip P.negClip P.rhat P.clipq (y[i.val]'(hy' ▸ i.isLt)))
          have hfin := (le_of_eq hd).trans (hs.trans (le_of_eq (show _ =
            ((alignBound P (2^gridBits / a) dim Δ * alignBound P (2^gridBits / a) dim Δ : ℚ) : ℝ) by
              unfold alignBound
              push_cast
              ring)))
          exact_mod_cast hfin }
    else none
  | _, _, _ => none

/-- The end-to-end mechanism: binary64 alignment followed by the
    integer-center measurement, chained with OpenDP's checked composition.
    Its privacy map sends an input L2 bound `Δ` to
    `zCDP (ρ̂ dim (alignBound Δ))`; see `makeFloatIndices_map` and `makeFloatIndices_public`. -/
def makeFloatIndices (domain : VectorDomain (FloatDomain Float)) (dim : Nat) (clip rhat : Float) (a : ℚ)
    (R t : Nat) :
    Option (VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat) (Option (List ℤ))) :=
  match makeAlignment domain dim clip rhat a,
      makeIndices { elementDomain := {}, size := some dim } dim R t with
  | some f, some m => thenMeasurement f m
  | _, _ => none

/-! ### The end-to-end theorem -/

theorem makeAlignment_spec (domain : VectorDomain (FloatDomain Float)) (dim : Nat)
    (clip rhat : Float) (a : ℚ)
    (f : VerifiedTransformation (VectorDomain (FloatDomain Float)) (L2Distance Rat)
      (VectorDomain (IntDomain Int)) (L2Distance Rat))
    (h : makeAlignment domain dim clip rhat a = some f) :
    ∃ c rq, decodeFloat clip = some c ∧ decodeFloat rhat = some rq ∧ 0 ≤ c ∧ 0 < rq ∧ 0 < a ∧
      |rq - 2^gridBits / a| ≤ unitRoundoff * (2^gridBits / a) ∧
      f.inputDomain = domain ∧
      f.outputDomain = { elementDomain := {}, size := some dim } ∧
      ∀ Δ : ℚ, f.map Δ = 2^gridBits / a * Δ +
        (ceilSqrt dim : ℚ) * (2 * (1/2 + c * (unitRoundoff * rq + |rq - 2^gridBits / a|))) := by
  unfold makeAlignment at h
  split at h
  · rename_i c nc rq hc hn hr
    split_ifs at h with hv
    cases h
    exact ⟨c,rq,hc,hr,hv.2.1,hv.2.2.1,hv.2.2.2.2.1,hv.2.2.2.2.2.2.2.1,rfl,rfl,fun _ => rfl⟩
  · cases h

theorem makeIndices_spec (domain : VectorDomain (IntDomain Int)) (dim R t : Nat)
    (m : VerifiedMeasurement (VectorDomain (IntDomain Int)) (L2Distance Rat) (Option (List ℤ)))
    (h : makeIndices domain dim R t = some m) :
    m.inputDomain = domain ∧ ∀ q, m.map q = PrivacyGuarantee.zCDP (rhoHat dim q) := by
  unfold makeIndices at h
  split_ifs at h
  cases h
  exact ⟨rfl,fun _ => rfl⟩

/-- **End-to-end privacy map.** A successfully constructed mechanism is a
    `VerifiedMeasurement` (so `m.toMeasurement.IsSound`), and its map sends an
    input L2 bound `Δ` to `zCDP(ρ̂(dim, D̂))` with the public grid bound
    `D̂ = rΔ + ⌈√dim⌉ (1 + 2 clip (u r̂ + |r̂ - r|))`, `r = 2^42/a`. -/
theorem makeFloatIndices_map (domain : VectorDomain (FloatDomain Float)) (dim : Nat) (clip rhat : Float)
    (a : ℚ) (R t : Nat)
    (m : VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat) (Option (List ℤ)))
    (h : makeFloatIndices domain dim clip rhat a R t = some m) :
    ∃ c rq, decodeFloat clip = some c ∧ decodeFloat rhat = some rq ∧
      |rq - 2^gridBits / a| ≤ unitRoundoff * (2^gridBits / a) ∧
      m.inputDomain = domain ∧
      ∀ Δ : ℚ, m.map Δ = PrivacyGuarantee.zCDP (rhoHat dim (2^gridBits / a * Δ +
        (ceilSqrt dim : ℚ) * (2 * (1/2 + c * (unitRoundoff * rq + |rq - 2^gridBits / a|))))) := by
  unfold makeFloatIndices at h
  split at h
  · rename_i f g hf hg
    obtain ⟨c,rq,hc,hr,-,-,-,hrr,hin,-,hmap⟩ := makeAlignment_spec _ _ _ _ _ f hf
    obtain ⟨-,hgm⟩ := makeIndices_spec _ _ _ _ g hg
    unfold thenMeasurement at h
    split_ifs at h
    cases h
    refine ⟨c,rq,hc,hr,hrr,hin,fun Δ => ?_⟩
    change g.map (f.map Δ) = _
    rw [hmap,hgm]
  · cases h

theorem makeFloatIndices_sound (domain : VectorDomain (FloatDomain Float)) (dim : Nat) (clip rhat : Float)
    (a : ℚ) (R t : Nat)
    (m : VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat) (Option (List ℤ)))
    (_h : makeFloatIndices domain dim clip rhat a R t = some m) :
    m.toMeasurement.IsSound := m.sound

theorem rhoHat_mono (d : Nat) (D D' : ℚ) (h0 : 0 ≤ D) (h : D ≤ D') : rhoHat d D ≤ rhoHat d D' := by
  unfold rhoHat
  have : D^2 ≤ D'^2 := pow_le_pow_left₀ h0 h 2
  gcongr

/-- **Corollary 2.2, end to end.** For inputs in the domain at L2 distance `Δ`,
    the released laws satisfy zCDP at `ρ̂(dim, D_public / g)` in both orders, with
    `D_public = Δ + ⌈√dim⌉ (g + 2(2u+u²) clip)` and `g = a/2^42`, computed from
    public quantities only. -/
theorem makeFloatIndices_public (domain : VectorDomain (FloatDomain Float)) (dim : Nat) (clip rhat : Float)
    (a : ℚ) (R t : Nat)
    (m : VerifiedMeasurement (VectorDomain (FloatDomain Float)) (L2Distance Rat) (Option (List ℤ)))
    (h : makeFloatIndices domain dim clip rhat a R t = some m) (c : ℚ)
    (hc : decodeFloat clip = some c) (x y : List Float) (hx : Domain.member m.inputDomain x)
    (hy : Domain.member m.inputDomain y) (Δ : ℚ)
    (hxy : MetricSpace.close m.inputDomain m.inputMetric x y Δ) :
    ZCDP.Holds (rhoHat dim ((Δ + (ceilSqrt dim : ℚ) * (a / 2^gridBits +
        2 * (2 * unitRoundoff + unitRoundoff^2) * c)) * (2^gridBits / a)))
        (m.eval x).law (m.eval y).law ∧
      ZCDP.Holds (rhoHat dim ((Δ + (ceilSqrt dim : ℚ) * (a / 2^gridBits +
        2 * (2 * unitRoundoff + unitRoundoff^2) * c)) * (2^gridBits / a)))
        (m.eval y).law (m.eval x).law := by
  obtain ⟨c',rq,hc',hr,hrr,hin,hmap⟩ := makeFloatIndices_map _ _ _ _ _ _ _ m h
  obtain rfl : c' = c := Option.some.inj (hc'.symm.trans hc)
  have hval : 0 ≤ c' ∧ 0 < a ∧ 0 < rq := by
    unfold makeFloatIndices at h
    split at h
    · rename_i f g hf _
      obtain ⟨_,_,hc2,hr2,hc0,hr0,ha,_⟩ := makeAlignment_spec _ _ _ _ _ f hf
      obtain rfl : _ = c' := Option.some.inj (hc2.symm.trans hc')
      obtain rfl : _ = rq := Option.some.inj (hr2.symm.trans hr)
      exact ⟨hc0,ha,hr0⟩
    · cases h
  have hΔ : 0 ≤ Δ := by
    have h' := hxy
    rw [hin] at h'
    exact h'.1
  have hg := m.private' x y Δ hx hy hxy
  rw [hmap] at hg
  set D : ℚ := 2^gridBits / a * Δ +
    (ceilSqrt dim : ℚ) * (2 * (1/2 + c' * (unitRoundoff * rq + |rq - 2^gridBits / a|)))
  have hu := unitRoundoff_nonneg
  have ha := hval.2.1
  have hD0 : 0 ≤ D := by
    have := hval.1
    have := hval.2.2
    positivity
  have hDle : D ≤ (Δ + (ceilSqrt dim : ℚ) * (a / 2^gridBits +
      2 * (2 * unitRoundoff + unitRoundoff^2) * c')) * (2^gridBits / a) := by
    have h1 := alignBound_le_public c' rq a hval.1 ha hrr Δ (ceilSqrt dim) (by positivity)
    have hgr : a / 2^gridBits * (2^gridBits / a) = 1 := by field_simp
    calc D = D * (a / 2^gridBits) * (2^gridBits / a) := by rw [mul_assoc,hgr,mul_one]
      _ ≤ _ := by gcongr
  have hmono := rhoHat_mono dim D _ hD0 hDle
  exact ⟨ZCDP.weaken _ _ _ _ (DirectionalGuarantee.zCDPBound_sound _ _ _ hg.1 _ rfl) hmono,
    ZCDP.weaken _ _ _ _ (DirectionalGuarantee.zCDPBound_sound _ _ _ hg.2 _ rfl) hmono⟩

end OpenDPKernels
