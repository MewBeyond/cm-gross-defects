import Gross.PlaceRank

/-! Recovery of signed coordinates from the two local spans. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))

lemma bisect {U : Type} [AddCommGroup U] [Module K U] (h2 : (2:K) ≠ 0)
    {x y z : U} (h : Along K x (y+z)) (e : Along K x (y-z)) :
    Along K x y ∧ Along K x z := by
  rw [along_span] at h e
  have hy := (K ∙ x).smul_mem (2:K)⁻¹ ((K ∙ x).add_mem h e)
  have hz := (K ∙ x).smul_mem (2:K)⁻¹ ((K ∙ x).sub_mem h e)
  rw [show y+z+(y-z) = (2:K) • y by rw [two_smul];abel,inv_smul_smul₀ h2] at hy
  rw [show y+z-(y-z) = (2:K) • z by rw [two_smul];abel,inv_smul_smul₀ h2] at hz
  exact ⟨along_span.mpr hy,along_span.mpr hz⟩

def atSplit (x y u : I → E) (i : I) :=
  Along K (x i,R x i) ((y i,R y i)+(u i,B u i)) ∧
  Along K (x i,R x i) ((y i,R y i)-(u i,B u i))

def Allowed (x y u : I → E) :=
  (∀ i ∈ T, atSplit R B x y u i) ∧ (∀ i ∉ T, Along K (x i) (y i) ∧ u i = 0)

theorem resolve (h2 : (2:K) ≠ 0) {x y u : I → E} (h : Allowed T R B x y u) :
    ∃ c b : I → K, y = weights x c ∧ u = weights x b ∧
    test T R R x c = 0 ∧ test T R B x b = 0 ∧ cutTo (Tᶜ) b = 0 := by
  have atEach (i : I) : ∃ c b : K, y i = c • x i ∧ u i = b • x i ∧
      (i ∈ T → R y i = c*R x i ∧ B u i = b*R x i) ∧ (i ∉ T → b = 0) := by
    by_cases hi : i ∈ T
    · obtain ⟨h₁,h₂⟩ := h.1 i hi
      obtain ⟨⟨c,hc⟩,⟨b,hb⟩⟩ := bisect h2 h₁ h₂
      exact ⟨c,b,congrArg Prod.fst hc,congrArg Prod.fst hb,fun _ =>
        ⟨congrArg Prod.snd hc,congrArg Prod.snd hb⟩,fun q => (q hi).elim⟩
    · obtain ⟨⟨c,hc⟩,hu⟩ := h.2 i hi
      exact ⟨c,0,hc,hu.trans (zero_smul K _).symm,fun q => (hi q).elim,fun _ => rfl⟩
  choose c b hz using atEach
  have hy : y = weights x c := funext fun i => (hz i).1
  have hu : u = weights x b := funext fun i => (hz i).2.1
  refine ⟨c,b,hy,hu,?_,?_,?_⟩
  · rw [zeros,← hy]
    exact fun i hi => ((hz i).2.2.1 hi).1
  · rw [zeros,← hu]
    exact fun i hi => ((hz i).2.2.1 hi).2
  · exact funext fun i => (hz i.val).2.2.2 i.property

lemma restore (x : I → E) (c : I → K) (h : test T R R x c = 0) :
    Allowed T R B x (weights x c) 0 := by
  constructor
  · intro i hi
    have e : (weights x c i,R (weights x c) i) = c i • (x i,R x i) :=
      Prod.ext rfl ((zeros T R R _ _).mp h i hi)
    have z : ((0 : I → E) i,B 0 i) = (0 : E × K) :=
      Prod.ext rfl (congrFun (map_zero B) i)
    rw [atSplit,z,add_zero,sub_zero]
    exact ⟨⟨c i,e⟩,⟨c i,e⟩⟩
  · exact fun i _ => ⟨⟨c i,rfl⟩,rfl⟩

end Gross.Places
