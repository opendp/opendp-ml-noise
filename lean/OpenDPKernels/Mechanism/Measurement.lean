module

public import OpenDPKernels.Implementation.Native
public import OpenDPKernels.Privacy.Vector

@[expose] public section

/-! The mechanism on integer centers as an OpenDP measurement
(PRIVACY.md sections 1.1-1.3 and Theorem 2.1).

The input is a vector of integer centers `C0` on the center grid, under the
L2 metric in grid units. The measurement clamps each center to `[-R, R]`,
releases the lattice index `I` of every coordinate, or a single FAIL
(`none`). `R = 0` is the constant-zero release with no draws and no FAIL.
Each coordinate runs `nativeRelease`: the native decision procedures (capped
shell run, byte-filtered acceptance, lazy finalizer from the packed depth) on
full-width uniform draws; its law is that of the eager reference
(`nativeRelease_law`). The randomness is ideal (uniform bytes); no
pseudorandom generator is modelled here. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler

/-! ### Postprocessing and self-divergence -/

theorem ZCDP.self (rho : Rat) (h0 : 0 ≤ rho) (p : Law A) (hp : p.IsProbability) :
    ZCDP.Holds rho p p := by
  have hfin (a : A) : p a ≠ ∞ := p.point_ne_top hp a
  refine ⟨h0,fun a => ⟨hfin a,hfin a⟩,fun α hα => ?_⟩
  have he (a : A) : p a ^ α * p a ^ (1-α) = p a := by
    by_cases hz : p a = 0
    · rw [hz,ENNReal.zero_rpow_of_pos (by linarith),zero_mul]
    · rw [← ENNReal.rpow_add _ _ hz (hfin a),add_sub_cancel,ENNReal.rpow_one]
  simp only [he]
  rw [hp,← ENNReal.ofReal_one]
  apply ENNReal.ofReal_le_ofReal
  apply Real.one_le_exp
  have : (0 : ℝ) ≤ rho := by exact_mod_cast h0
  have : 0 ≤ α * (α - 1) := by nlinarith
  nlinarith

/-! ### Index encoding -/

theorem rnEven_abs_le (x : ℤ) (s : Nat) : |rnEven x s| ≤ |x| + 1 := by
  have hm : (1 : ℤ) ≤ 2^s := one_le_pow₀ (by norm_num)
  have hd := Int.mul_ediv_add_emod x (2^s)
  have hr0 := Int.emod_nonneg x (show (2:ℤ)^s ≠ 0 by positivity)
  have hr1 := Int.emod_lt_of_pos x (show (0:ℤ) < 2^s by positivity)
  have hq : |x / 2^s| ≤ |x| := by
    rw [abs_le]
    constructor
    · rcases le_or_gt 0 (x / 2^s) with h | h
      · have := neg_abs_le x
        nlinarith [abs_nonneg x]
      · have : 2^s * (x / 2^s + 1) ≤ x / 2^s + 1 := by nlinarith
        have := le_abs_self (-x)
        rw [abs_neg] at this
        nlinarith
    · rcases le_or_gt 0 (x / 2^s) with h | h
      · have := le_abs_self x
        nlinarith
      · have := abs_nonneg x
        omega
  unfold rnEven
  simp only
  split_ifs <;> rw [abs_le] at hq ⊢ <;> constructor <;> omega

/-- Lattice indices in `[-B, B]` as `Fin (2B+1)`. -/
def encIndex (B : Nat) (I : ℤ) : Fin (2*B+1) :=
  ⟨(max 0 (min (I + B) (2*B))).toNat, by omega⟩

def decIndex (B : Nat) (j : Fin (2*B+1)) : ℤ := (j.val : ℤ) - B

theorem dec_enc (B : Nat) (I : ℤ) (h : |I| ≤ B) : decIndex B (encIndex B I) = I := by
  rw [abs_le] at h
  simp only [decIndex,encIndex]
  omega

/-- The index bound `2R+1` of `outIndex`. -/
def indexBound (R : Nat) : Nat := 2*R+1

theorem outIndex_abs_le (R : Nat) (t : Nat) (N : ℤ) : |outIndex R t N| ≤ (indexBound R : ℤ) := by
  have h := rnEven_abs_le (max (-2*(R:ℤ)) (min (2*N+1) (2*R))) (t+1)
  have hc : |max (-2*(R:ℤ)) (min (2*N+1) (2*R))| ≤ 2*R := by
    rw [abs_le]
    constructor <;> omega
  unfold outIndex indexBound
  push_cast
  linarith

/-! ### The mechanism -/

/-- Integer clamp of a center to `[-R, R]`. -/
def clampCenter (R : Nat) (c : ℤ) : ℤ := max (-(R:ℤ)) (min c R)

/-- The coordinate output: the encoded lattice index of grid position `N`. -/
def outCode (R t : Nat) (N : ℤ) : Fin (2*indexBound R+1) :=
  encIndex (indexBound R) (outIndex R t N)

/-- The encoding is lossless: decoding a released code gives back `outIndex`. -/
theorem decIndex_outCode (R t : Nat) (N : ℤ) :
    decIndex (indexBound R) (outCode R t N) = outIndex R t N :=
  dec_enc _ _ (outIndex_abs_le R t N)

/-- Read the released codes of every coordinate back as lattice indices. -/
def finishIndices (d : Nat) (zs : List (Option (Fin (2*indexBound R+1)))) : Option (List ℤ) :=
  (listRelease d zs).map fun v => List.ofFn fun i => decIndex (indexBound R) (v i)

/-- The executable release on a list of integer centers, one `nativeRelease` per
    coordinate. -/
def indexSampler (R t : Nat) (x : List ℤ) : Sampler (Option (List ℤ)) :=
  if R = 0 then Sampler.pure (some (List.replicate x.length 0))
  else map (finishIndices (R := R) x.length)
    (vectorNoise (nativeRelease (encIndex (indexBound R)) R t) (x.map (clampCenter R)))

theorem indexSampler_law (R t : Nat) (hR : R ≠ 0) (ht : 1 ≤ t) (C : Fin d → ℤ) :
    (indexSampler R t (List.ofFn C)).law =
      (vectorRelease (outCode R t) (fun i => clampCenter R (C i))).push
        (Option.map fun v => List.ofFn fun i => decIndex (indexBound R) (v i)) := by
  simp only [indexSampler,hR,↓reduceIte]
  rw [map_law_push,List.map_ofFn,List.length_ofFn,
    vectorNoise_law_of _ (outCode R t) (fun c => nativeRelease_law _ R t (by positivity) ht c),
    ← vectorNoise_release_law]
  have h := vectorSampler_law (outCode R t) (fun i => clampCenter R (C i))
  rw [vectorSampler,map_law_push] at h
  rw [← h,Law.push_comp]
  rfl

theorem indexSampler_normalized (R t : Nat) (ht : 1 ≤ t) (x : List ℤ) :
    (indexSampler R t x).Normalized := by
  unfold indexSampler
  split
  · exact pure_normalized _
  · apply map_normalized
    apply vectorNoise_normalized
    intro c
    change (∑' o, (nativeRelease (encIndex (indexBound R)) R t c).law o) = 1
    rw [nativeRelease_law _ R t (by positivity) ht]
    exact release_probability _ _

theorem sum_sq_clamp (R : Nat) (C C' : Fin d → ℤ) :
    ∑ i, (((clampCenter R (C i) - clampCenter R (C' i) : ℤ) : ℝ))^2 ≤
      ∑ i, (((C i - C' i : ℤ) : ℝ))^2 := by
  apply Finset.sum_le_sum
  intro i _
  have h : |clampCenter R (C i) - clampCenter R (C' i)| ≤ |C i - C' i| := by
    unfold clampCenter
    rw [abs_le]
    constructor <;> rcases abs_cases (C i - C' i) with ⟨h1,_⟩ | ⟨h1,_⟩ <;> omega
  have h' : |((clampCenter R (C i) - clampCenter R (C' i) : ℤ) : ℝ)| ≤ |((C i - C' i : ℤ) : ℝ)| := by
    exact_mod_cast h
  exact sq_le_sq.2 h'

/-- Theorem 2.1 for the integer-center measurement, including `R = 0`. -/
theorem indexSampler_zCDP (R t : Nat) (ht : 1 ≤ t) (hE1 : 2 * (R:ℤ) ≤ 2^gridBits * K)
    (C C' : Fin d → ℤ) (q : ℚ) (h0 : 0 ≤ q) (hD : ∑ i, (((C i - C' i : ℤ) : ℝ))^2 ≤ (q:ℝ)^2) :
    ZCDP.Holds (rhoHat d q) (indexSampler R t (List.ofFn C)).law (indexSampler R t (List.ofFn C')).law := by
  by_cases hR : R = 0
  · have he : indexSampler R t (List.ofFn C) = indexSampler R t (List.ofFn C') := by
      simp [indexSampler,hR]
    rw [he]
    exact ZCDP.self _ (by unfold rhoHat; positivity) _ (indexSampler_normalized R t ht _)
  rw [indexSampler_law R t hR ht,indexSampler_law R t hR ht]
  apply ZCDP.push _ _ _ (vectorRelease_probability _ _) (vectorRelease_probability _ _)
  have hC (C : Fin d → ℤ) (i : Fin d) : -(R:ℤ) ≤ clampCenter R (C i) ∧ clampCenter R (C i) ≤ R := by
    unfold clampCenter
    omega
  exact vector_zCDP (encIndex (indexBound R)) R t (by positivity) hE1 _ _ (hC C) (hC C') q h0
    ((sum_sq_clamp R C C').trans hD)

/-! ### Constructor -/

theorem coordinateDistance_ofFn (C C' : Fin d → ℤ) :
    ((coordinateDistance 2 (List.ofFn C) (List.ofFn C') : ℕ) : ℝ) =
      ∑ i, (((C i - C' i : ℤ) : ℝ))^2 := by
  induction d with
  | zero => simp [coordinateDistance]
  | succ d ih =>
    rw [List.ofFn_succ,List.ofFn_succ,Fin.sum_univ_succ,← ih (fun i => C i.succ) (fun i => C' i.succ)]
    simp only [coordinateDistance,List.zipWith_cons_cons,List.sum_cons,Nat.cast_add,Nat.cast_pow]
    congr 1
    have h := Int.natAbs_sq (IntegerCarrier.embed (C 0) - IntegerCarrier.embed (C' 0))
    have h' : (((IntegerCarrier.embed (C 0) - IntegerCarrier.embed (C' 0)).natAbs : ℤ) : ℝ)^2 =
        (((C 0 - C' 0 : ℤ)) : ℝ)^2 := by exact_mod_cast h
    simpa using h'

theorem list_eq_ofFn {α : Type} (x : List α) (h : x.length = d) :
    List.ofFn (fun i : Fin d => x[i.val]'(h ▸ i.isLt)) = x :=
  List.ext_getElem (by simp [h]) (fun i _ _ => by simp)

/-- The measurement on integer centers of dimension `dim` (PRIVACY.md 1.1-1.3).
    It rejects the configuration unless the domain fixes the dimension, E1 holds
    (`2R ≤ 2^q K`), and `1 ≤ t ≤ q - 1`. The privacy map sends an L2 bound
    in grid units to `rhoHat dim`. -/
def makeIndices (domain : VectorDomain (IntDomain Int)) (dim R t : Nat) :
    Option (VerifiedMeasurement (VectorDomain (IntDomain Int)) (L2Distance Rat) (Option (List ℤ))) :=
  if hs : domain.size = some dim then
    if hE : 2 * (R:ℤ) ≤ 2^gridBits * K then
      if ht : 1 ≤ t ∧ t ≤ gridBits - 1 then
        some {
          inputDomain := domain
          inputMetric := .unit
          inputCompatible := True.intro
          eval := indexSampler R t
          map (q : Rat) := PrivacyGuarantee.zCDP (rhoHat dim q)
          normalized x _ := indexSampler_normalized R t ht.1 x
          private' x y (q : Rat) hx hy h := by
            change 0 ≤ q ∧ x.length = y.length ∧ (coordinateDistance (A := ℤ) 2 x y : Rat) ≤ q*q at h
            have hx' : x.length = dim := by
              have := hx.1
              rw [hs] at this
              exact this
            have hy' : y.length = dim := h.2.1 ▸ hx'
            rw [← list_eq_ofFn x hx',← list_eq_ofFn y hy'] at h ⊢
            have hD (C C' : Fin dim → ℤ)
                (h : (coordinateDistance 2 (List.ofFn C) (List.ofFn C') : Rat) ≤ q*q) :
                ∑ i, (((C i - C' i : ℤ) : ℝ))^2 ≤ (q:ℝ)^2 := by
              rw [← coordinateDistance_ofFn,sq]
              exact_mod_cast h
            apply PrivacyGuarantee.zCDP_sound
            · exact indexSampler_zCDP R t ht.1 hE _ _ q h.1 (hD _ _ h.2.2)
            · apply indexSampler_zCDP R t ht.1 hE _ _ q h.1 (hD _ _ ?_)
              rw [coordinateDistance_comm]
              exact h.2.2 }
      else none
    else none
  else none

end OpenDPKernels
