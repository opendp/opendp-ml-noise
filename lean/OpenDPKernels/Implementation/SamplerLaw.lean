module

public import OpenDP.Samplers

@[expose] public section

/-! Law-level facts about `Sampler` programs: monad laws of `Sampler.law`, and
splitting a sum over `Option`. Not specific to this mechanism. -/

open scoped ENNReal

namespace OpenDPKernels

open OpenDP

open Compact (Sampler)
open Compact.Sampler

theorem tsum_opt {X : Type} (f : Option X → ℝ≥0∞) : ∑' o, f o = f none + ∑' x, f (some x) := by
  have h := (Equiv.optionEquivSumPUnit.{0} X).symm.tsum_eq f
  rw [← h,Summable.tsum_sum CompleteLattice.summable CompleteLattice.summable,add_comm]
  simp [Equiv.optionEquivSumPUnit_symm_inl,Equiv.optionEquivSumPUnit_symm_inr]

/-! ### Law-level monad facts -/

theorem law_bind_congr {A B : Type} (p p' : Sampler A) (f f' : A → Sampler B)
    (hp : p.law = p'.law) (hf : ∀ a, (f a).law = (f' a).law) :
    (p.bind f).law = (p'.bind f').law := by
  funext b
  rw [law_bind, law_bind, hp]
  simp only [hf]

theorem law_bind_assoc {A B X : Type} (p : Sampler A) (f : A → Sampler B) (g : B → Sampler X) :
    ((p.bind f).bind g).law = (p.bind fun a => (f a).bind g).law := by
  funext x
  simp only [law_bind]
  simp only [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left, mul_assoc]
  exact tsum_comm

theorem law_pure_bind {A B : Type} (a : A) (f : A → Sampler B) :
    ((Sampler.pure a).bind f).law = (f a).law := by
  classical
  funext b
  rw [law_bind, tsum_eq_single a]
  · simp [law_pure]
  · intro a' ha
    simp [law_pure, ha]

theorem law_map_bind {A B X : Type} (p : Sampler A) (k : A → Sampler B) (f : B → X) :
    (map f (p.bind k)).law = (p.bind fun a => map f (k a)).law :=
  law_bind_assoc _ _ _

theorem law_bind_map {A B X : Type} (p : Sampler A) (f : A → B) (k : B → Sampler X) :
    ((map f p).bind k).law = (p.bind fun a => k (f a)).law := by
  unfold map
  rw [law_bind_assoc]
  exact law_bind_congr _ _ _ _ rfl fun a => law_pure_bind _ _

theorem law_map_map {A B X : Type} (p : Sampler A) (f : A → B) (g : B → X) :
    (map g (map f p)).law = (map (fun a => g (f a)) p).law := by
  unfold map
  rw [law_bind_assoc]
  exact law_bind_congr _ _ _ _ rfl fun a => law_pure_bind _ _

theorem law_map_pure {A B : Type} (a : A) (f : A → B) :
    (map f (Sampler.pure a)).law = (Sampler.pure (f a)).law :=
  law_pure_bind _ _

theorem law_map_apply {A B : Type} [DecidableEq B] (f : A → B) (p : Sampler A) (y : B) :
    (Sampler.map f p).law y = ∑' a, p.law a * (if y = f a then 1 else 0) := by
  unfold Sampler.map
  rw [law_bind]
  simp only [law_pure]

end OpenDPKernels
