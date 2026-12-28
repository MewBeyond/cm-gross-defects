import Gross.Coordinates
import Gross.Decomposition

/-! The closure theorem with the dimension of the witness exactly specified.
The decomposition quotient and quotient localization give the same levels. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {I J K V : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] {x : V} {U : Submodule K V}

theorem exact_subspace (hx : x ≠ 0) (hu : x ∈ U) (r : ℕ) (hr : r+1 ≤ finrank K U) :
    ∃ T : Submodule K V, x ∈ T ∧ T ≤ U ∧ finrank K T = r+1 := by
  induction r with
  | zero => exact ⟨_,mem_span_singleton_self x,(span_singleton_le_iff_mem _ _).mpr hu,
      finrank_span_singleton hx⟩
  | succ r ih =>
    obtain ⟨T,ht,h,hd⟩ := ih (by omega)
    obtain ⟨y,hy,hn⟩ := findOutside (show finrank K T < finrank K U by omega)
    refine ⟨_,Submodule.mem_sup_left ht,sup_le h ((span_singleton_le_iff_mem _ _).mpr hy),?_⟩
    have hne : y ≠ 0 := fun e => hn (e.symm ▸ T.zero_mem)
    have h1 := T.finrank_sup_add_finrank_inf_eq (K ∙ y)
    rw [finrank_span_singleton hne] at h1
    have h2 := finrank_lt_finrank_of_lt
      (show T < T ⊔ (K ∙ y) from lt_of_le_not_ge le_sup_left
        fun e => hn (e (Submodule.mem_sup_right (mem_span_singleton_self y))))
    omega

section
variable {F X : Type} [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
  [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X]
  [Fintype I] [Fintype J]

theorem decomposition_levels (L : I → X →ₗ[F] (J → F)) (hL : Separates L)
    (v : X) (hv : v ≠ 0) (r : ℕ) :
    v ∈ closure {w | w ≠ 0 ∧ r ≤ decompositionRank L w} ↔
    ∃ U : Submodule F X, v ∈ U ∧ Thin L U ∧ finrank F U = r+1 := by
  have he : {w | w ≠ 0 ∧ r ≤ decompositionRank L w} = {w | w ≠ 0 ∧ r ≤ defect L w} := by
    ext w
    exact and_congr_right fun h => by rw [decomposition_formula L w h]
  rw [he,all_targets L hL]
  constructor
  · rintro ⟨S,hs,ht,hd⟩
    obtain ⟨U,hu,h,hr⟩ := exact_subspace hv hs r hd
    refine ⟨U,hu,fun i => ?_,hr⟩
    obtain ⟨y,hy⟩ := ht i
    exact ⟨y,fun x hx => hy _ (h hx)⟩
  · rintro ⟨S,hs,ht,hd⟩
    exact ⟨S,hs,ht,hd.ge⟩

end
end Gross
