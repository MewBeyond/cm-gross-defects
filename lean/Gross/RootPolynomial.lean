import Gross.RootCriterion

/-! The criterion applies in particular to full root sets. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Polynomial

variable {α : Type} [Fintype α] {v : α → K} {E : IntermediateField ℚ K}

/-- A labelled enumeration of the distinct roots of a polynomial supplies
both algebraicity and stability in the ambient algebraically closed field. -/
theorem stable_roots (P : Polynomial E) (hp : P ≠ 0) (hi : Function.Injective v)
    (hv : ∀ x, aeval x P = 0 ↔ x ∈ Set.range v) :
    (∀ i, IsAlgebraic E (v i)) ∧ Stable E v := by
  have hr (i : α) := (hv (v i)).mpr (Set.mem_range_self i)
  refine ⟨fun i => ⟨P,hp,hr i⟩,?_⟩
  intro σ hσ
  have hs (i : α) : σ (v i) ∈ Set.range v := by
    rw [← hv]
    change aeval ((baseAut hσ).toAlgHom (v i)) P = 0
    rw [aeval_algHom_apply,hr,map_zero]
  choose g hg using hs
  have hinj : Function.Injective g := by
    intro i j h
    apply hi
    apply σ.injective
    rw [← hg,← hg,h]
  exact ⟨Equiv.ofBijective g hinj.bijective_of_finite,fun i => (hg i).symm⟩

open Fintype Permutation

theorem polynomial_criterion [IsAlgClosed K] [DecidableEq α]
    {p : ℕ} {val : K → ℚ} {ex L : K → K}
    (hd : DiskLaws p val ex L) (ps : Numerical p val ex)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (P : Polynomial E) (hp : P ≠ 0) (hi : Function.Injective v)
    (hv : ∀ x, aeval x P = 0 ↔ x ∈ Set.range v)
    (hg : alternatingGroup α ≤ groupOf v E)
    (s : Finset α) (hc : 39 + s.card ≤ card α) (hn : card α ≤ 42)
    (budget : List ℕ) :
    Obtain L E v s budget ↔ Schedule (card α) s.card budget := by
  obtain ⟨ha,hst⟩ := stable_roots P hp hi hv
  exact criterion hd ps h he ha hi hg hst s hc hn budget

end Gross.LogTower
