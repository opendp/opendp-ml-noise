module

public import OpenDPKernels.Spec.Release
public import OpenDPKernels.Implementation.SamplerLaw
public import OpenDP.Measurements.Vector
public import OpenDP.Samplers.Uniform
public import OpenDP.Measures

@[expose] public section

/-! Eager executable reference for one K2 coordinate (K2-LAW.md section 1,
PRIVACY.md 1.3), with its law proved equal to `release`.

Every random quantity of the finite law is drawn in full: the shell from a
geometric run, `J` uniform on `[0,2^60)`, `V` uniform on `[0,2^(n+63))`
with acceptance iff `V < E`, and a fair sign. This is a reference
semantics, not the native byte layout: the native sampler resolves `V`
lazily from prefixes and reads its own counter-addressed stream, so the
two do not consume identical bit streams. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler

/-- The shell of a geometric run `g`: `k` if `g = k²` with `k ≤ K`, else reject. -/
def shellOfRun (g : Nat) : Option Nat :=
  if g.sqrt * g.sqrt = g ∧ g.sqrt ≤ K then some g.sqrt else none

/-- Shell `k` with mass `2^-(k²+1)` for `k ≤ K`, else `none`. -/
def shellSampler : Sampler (Option Nat) := map shellOfRun geom

/-- The comparison `V < E` for `V` uniform on `[0, 2^(n+63))`. -/
def acceptSampler (k J : Nat) : Sampler Bool :=
  Sampler.threshold (threshold k J).2
    (uniformBelow (2^((threshold k J).1 + 63)) (Nat.two_pow_pos _))

/-- One complete proposal; `none` is rejection. -/
def proposalSampler : Sampler (Option (Nat × Nat)) :=
  shellSampler.bind fun
    | none => Sampler.pure none
    | some k => (uniformBelow (2^60) (Nat.two_pow_pos _)).bind fun J =>
        map (fun a => if a then some (k,J.val) else none) (acceptSampler k J.val)

/-- At most `n` independent proposals, returning the first acceptance. -/
def attemptsSampler : Nat → Sampler (Option (Nat × Nat))
  | 0 => Sampler.pure none
  | n+1 => proposalSampler.bind fun
    | none => attemptsSampler n
    | some kJ => Sampler.pure (some kJ)

/-- The first acceptance of `M` proposals with a fair sign, or FAIL. -/
def signedSampler : Sampler (Option ((Nat × Nat) × Bool)) :=
  (attemptsSampler M).bind fun
    | none => Sampler.pure none
    | some kJ => map (fun s => some (kJ,s)) lazyFair

/-- One coordinate at aligned center `C`. -/
def releaseSampler (ψ : ℤ → Out) (C : ℤ) : Sampler (Option Out) :=
  map (Option.map fun x => ψ (gridIndex C x)) signedSampler

/-! ### Laws -/

theorem shellSampler_some (k : Nat) :
    shellSampler.law (some k) = if k ≤ K then shellMass k else 0 := by
  classical
  rw [shellSampler,map_law_push]
  unfold Law.push
  split_ifs with hk
  · rw [tsum_eq_single (k*k)]
    · have hs : (k*k).sqrt = k := Nat.sqrt_eq k
      rw [ite_eq_left (by simp [shellOfRun,hs,hk]),geom_law,shellMass,ENNReal.inv_pow,sq]
    · intro g hg
      apply ite_eq_right
      intro h
      unfold shellOfRun at h
      split_ifs at h with h'
      · exact absurd (by rw [← h'.1,Option.some.inj h]) hg
  · apply tsum_eq_zero_iff.2
    intro g
    apply ite_eq_right
    intro h
    unfold shellOfRun at h
    split_ifs at h with h'
    exact absurd (Option.some.inj h ▸ h'.2) hk

theorem acceptSampler_true (k J : Nat) : (acceptSampler k J).law true = acceptance k J := by
  have hE : (threshold k J).2 ≤ 2^((threshold k J).1 + 63) := by
    have h := acceptance_le_one k J
    unfold acceptance at h
    rw [ENNReal.div_le_iff (by simp) (by simp),one_mul] at h
    exact_mod_cast h
  rw [acceptSampler,threshold_true _ _ _ hE (uniformBelow_law _ _),acceptance]
  push_cast
  rfl

/-- An acceptance draw for `(k, J)` never releases another pair. -/
theorem accept_map_law_ne (s : Sampler Bool) {k J : Nat} {kJ : Nat × Nat} (h : (k,J) ≠ kJ) :
    (map (fun a => if a then some (k,J) else none) s).law (some kJ) = 0 := by
  classical
  rw [map_law_push]
  unfold Law.push
  refine tsum_eq_zero_iff.2 fun b => ?_
  cases b <;> simp [h]

theorem proposalSampler_some (kJ : Nat × Nat) :
    proposalSampler.law (some kJ) = acceptedMass kJ := by
  classical
  obtain ⟨k,J⟩ := kJ
  rw [proposalSampler,law_bind,tsum_opt,law_pure]
  simp only [reduceCtorEq,ite_false,mul_zero,zero_add]
  rw [tsum_eq_single k]
  · rw [shellSampler_some,law_bind]
    by_cases hJ : J < 2^60
    · rw [tsum_eq_single ⟨J,hJ⟩]
      · rw [uniformBelow_law,map_law_push]
        unfold Law.push
        rw [tsum_eq_single true]
        · simp only [ite_true,acceptSampler_true,acceptedMass]
          split_ifs with h1 h2 h2
          · rw [mul_assoc]; norm_num
          · exact absurd ⟨h1,hJ⟩ h2
          · exact absurd h2.1 h1
          · simp
        · intro b hb
          simp [Bool.eq_false_iff.2 hb]
      · intro J' hJ'
        rw [accept_map_law_ne _ fun h => hJ' (Fin.ext (Prod.mk.inj h).2), mul_zero]
    · have h0 : acceptedMass (k,J) = 0 := by
        unfold acceptedMass
        split_ifs with h
        · exact absurd h.2 hJ
        · rfl
      rw [h0]
      simp only [mul_eq_zero]
      right
      apply tsum_eq_zero_iff.2
      intro J'
      rw [accept_map_law_ne _ fun h => hJ (by rw [← (Prod.mk.inj h).2]; exact J'.isLt), mul_zero]
  · intro k' hk'
    rw [law_bind]
    simp only [mul_eq_zero]
    right
    apply tsum_eq_zero_iff.2
    intro J'
    rw [accept_map_law_ne _ fun h => hk' (Prod.mk.inj h).1, mul_zero]

theorem acceptSampler_normalized (k J : Nat) : (acceptSampler k J).Normalized :=
  map_normalized _ _ (uniformBelow_normalized _ _)

theorem proposalSampler_normalized : proposalSampler.Normalized := by
  apply normalized_bind _ _ (map_normalized _ _ geom_normalized)
  intro r
  cases r with
  | none => exact pure_normalized _
  | some k =>
    exact normalized_bind _ _ (uniformBelow_normalized _ _)
      fun _ => map_normalized _ _ (acceptSampler_normalized _ _)

theorem proposalSampler_law : proposalSampler.law = proposal := by
  funext o
  cases o with
  | some kJ => exact proposalSampler_some kJ
  | none =>
    have h := proposalSampler_normalized
    change (∑' o, proposalSampler.law o) = 1 at h
    rw [tsum_opt] at h
    simp only [proposalSampler_some] at h
    change _ = 1 - success
    rw [← h]
    exact (ENNReal.add_sub_cancel_right (ne_top_of_le_ne_top ENNReal.one_ne_top success_le_one)).symm

theorem attemptsSampler_law (n : Nat) : (attemptsSampler n).law = firstSuccess proposal n := by
  classical
  induction n with
  | zero =>
    funext o
    cases o <;> simp [attemptsSampler,firstSuccess,law_pure]
  | succ n ih =>
    funext o
    rw [attemptsSampler,law_bind,tsum_opt,proposalSampler_law,ih]
    cases o with
    | none =>
      simp only [law_pure,reduceCtorEq,ite_false,mul_zero,tsum_zero,add_zero]
      rfl
    | some x =>
      rw [tsum_eq_single x]
      · simp only [law_pure,ite_true,mul_one]
        rw [add_comm]
        rfl
      · intro y hy
        simp [law_pure,Ne.symm hy]

theorem signedSampler_law : signedSampler.law = signedLaw := by
  classical
  funext o
  rw [signedSampler,law_bind,tsum_opt,attemptsSampler_law]
  cases o with
  | none =>
    simp only [law_pure,ite_true,mul_one]
    rw [tsum_eq_zero_iff.2,add_zero]
    · rfl
    intro kJ
    rw [map_law_push]
    unfold Law.push
    simp
  | some x =>
    obtain ⟨kJ,s⟩ := x
    simp only [law_pure,reduceCtorEq,ite_false,mul_zero,zero_add]
    rw [tsum_eq_single kJ]
    · rw [map_law_push]
      unfold Law.push
      rw [tsum_eq_single s]
      · simp only [ite_true,lazyFair_law,one_div]
        rfl
      · intro s' hs
        simp [hs]
    · intro kJ' hk
      rw [map_law_push]
      unfold Law.push
      simp [hk]

/-- The eager reference has exactly the law of `release`. -/
theorem releaseSampler_law (ψ : ℤ → Out) (C : ℤ) : (releaseSampler ψ C).law = release ψ C := by
  rw [releaseSampler,map_law_push,signedSampler_law,release]

/-! ### Vector -/

/-- Read a list of the expected length as a vector, releasing it only if every
    coordinate succeeded. -/
def listRelease (d : Nat) (zs : List (Option B)) : Option (Fin d → B) :=
  if h : zs.length = d then allSome fun i => zs[i.val]'(h ▸ i.isLt) else none

/-- Independent coordinates in index order, then a single FAIL if any failed. -/
def vectorSampler (ψ : ℤ → Out) (C : Fin d → ℤ) : Sampler (Option (Fin d → Out)) :=
  map (listRelease d) (vectorNoise (releaseSampler ψ) (List.ofFn C))

/-- Independent coordinates, each with the law of `release`. -/
theorem vectorNoise_law_of (s : ℤ → Sampler (Option Out)) (ψ : ℤ → Out)
    (hs : ∀ c, (s c).law = release ψ c) (C : Fin d → ℤ) :
    (vectorNoise s (List.ofFn C)).law =
      (piLaw fun i => release ψ (C i)).push List.ofFn := by
  classical
  funext zs
  unfold Law.push
  by_cases h : zs.length = d
  · obtain ⟨z,rfl⟩ : ∃ z : Fin d → Option Out, List.ofFn z = zs :=
      ⟨fun i => zs[i.val]'(h ▸ i.isLt), by subst h; exact List.ofFn_getElem⟩
    rw [tsum_eq_single z]
    · rw [ite_eq_left rfl,vectorNoise_fin]
      simp only [hs,piLaw]
    · intro v hv
      exact ite_eq_right fun he => absurd (List.ofFn_inj.1 he) hv
  · rw [vectorNoise_length_zero _ _ _ (by simpa using Ne.symm h)]
    symm
    apply tsum_eq_zero_iff.2
    intro v
    exact ite_eq_right fun he => absurd (he ▸ List.length_ofFn) h

theorem vectorNoise_release_law (ψ : ℤ → Out) (C : Fin d → ℤ) :
    (vectorNoise (releaseSampler ψ) (List.ofFn C)).law =
      (piLaw fun i => release ψ (C i)).push List.ofFn :=
  vectorNoise_law_of _ ψ (releaseSampler_law ψ) C

/-- The eager vector reference has exactly the law of `vectorRelease`. -/
theorem vectorSampler_law (ψ : ℤ → Fin n) (C : Fin d → ℤ) :
    (vectorSampler ψ C).law = vectorRelease ψ C := by
  rw [vectorSampler,map_law_push,vectorNoise_release_law,Law.push_comp,vectorRelease]
  congr 1
  funext z
  simp [listRelease]

end OpenDPKernels
