import Gross.PlaceStar

/-! Density on arbitrary block subspaces, preserving all inactive split inequalities. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I J E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [Fintype I] [Fintype J]

def Predicted (T : Set I) (R B : (I → E) →ₗ[K] (I → K))
    (A : J → (I → E) →ₗ[K] K) (X : Submodule K (I → E)) (x : I → E) : Prop :=
  x ∈ X ∧ (∀ i, x i ≠ 0) ∧ (∀ j, A j x ≠ 0) ∧
  ∀ L : Submodule K (LocalData I E), Realizes T R B x L →
    finrank K L - 1 = (Fintype.card I - Fintype.card T) - 1

theorem density (T : Set I) (R B : (I → E) →ₗ[K] (I → K))
    (A : J → (I → E) →ₗ[K] K) (X U : Submodule K (I → E))
    (h2 : (2:K) ≠ 0) (hU : U ≤ X)
    {p : I} (hp : T = Set.univ ∨ p ∉ T) (h : Pivot T R B A U p)
    (x : I → E) (hm : x ∈ X) (hx : ∀ i, x i ≠ 0) :
    x ∈ closure {y | Predicted T R B A X y} := by
  obtain ⟨w,hw,he⟩ := generic T R B A U h2 hp h
  apply cofinite_limit (K := K) x w
  apply (he x hx).subset
  intro a ha hg
  apply ha
  refine ⟨X.add_mem hm (X.smul_mem a (hU hw)),hg.1.1,hg.2,?_⟩
  intro L hL
  rw [hg.1.2 L hL,width]
  omega

end Gross.Places
