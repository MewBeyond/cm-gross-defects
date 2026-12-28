import Gross.PlaceOpen

/-! A relatively open and dense locus with exact dimension in each support. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I J E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] [Fintype I] [Fintype J]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))
    (A : J → (I → E) →ₗ[K] K)

def Regular (x : I → E) := Sharp T R B x ∧ (∀ i, x i ≠ 0) ∧ (∀ j, A j x ≠ 0)

lemma isOpen_regular [CompleteSpace K] [FiniteDimensional K E] (p : I) :
    IsOpen {x | Regular T R B A x} := by
  have h : IsOpen {x | Sharp T R B x} := by
    simp only [sharp_iff T R B p,Set.setOf_and]
    exact (wide (family T R R) (width T)).inter (wide (plusFamily T R B) 0)
  have h₁ : IsOpen {x : I → E | ∀ i, x i ≠ 0} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => (isClosed_eq (continuous_apply i) continuous_const).isOpen_compl
  have h₂ : IsOpen {x | ∀ j, A j x ≠ 0} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun j =>
      (isClosed_eq (A j).continuous_of_finiteDimensional continuous_const).isOpen_compl
  exact h.inter (h₁.inter h₂)

theorem regular_support [CompleteSpace K] [FiniteDimensional K E]
    (X U : Submodule K (I → E)) (h2 : (2:K) ≠ 0) (hU : U ≤ X)
    {p : I} (hp : T = Set.univ ∨ p ∉ T) (h : Pivot T R B A U p) :
    ∃ O : Set (I → E), IsOpen O ∧
      (∀ x ∈ X, (∀ i, x i ≠ 0) → x ∈ closure (O ∩ (X : Set (I → E)))) ∧
      ∀ y ∈ O ∩ (X : Set (I → E)), Predicted T R B A X y := by
  refine ⟨{x | Regular T R B A x},isOpen_regular T R B A p,?_,?_⟩
  · obtain ⟨w,hw,hs,hn,hb,he⟩ := simultaneous T R B A U h
    intro x hm hx
    apply cofinite_limit (K := K) x w
    have hbad := ranks T R B hp hs hn hb x
    have hzero (i : I) : {t : K | (x+t • w) i = 0}.Finite :=
      avoid_zero (Or.inl (hx i))
    have hA (j : J) : {t : K | A j (x+t • w) = 0}.Finite := by
      apply (avoid_zero (K := K) (x := A j x) (y := A j w) (Or.inr (he j))).subset
      exact fun a ha => by simpa only [Set.mem_setOf_eq,map_add,map_smul] using ha
    apply (hbad.union ((Set.finite_iUnion hzero).union (Set.finite_iUnion hA))).subset
    intro t ht
    by_contra h'
    apply ht
    refine ⟨⟨?_,?_,?_⟩,X.add_mem hm (X.smul_mem t (hU hw))⟩
    · by_contra hn'
      exact h' (Or.inl hn')
    · exact fun i hi => h' (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨i,hi⟩)))
    · exact fun j hj => h' (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨j,hj⟩)))
  · intro y hy
    obtain ⟨⟨hr,hx,ha⟩,hm⟩ := hy
    refine ⟨hm,hx,ha,?_⟩
    intro L hL
    rw [size T R B h2 hx hr hL,width]
    omega

end Gross.Places
