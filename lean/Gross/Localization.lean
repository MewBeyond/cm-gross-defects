import Gross.Local
import Mathlib.LinearAlgebra.Quotient.Basic

/-! Quotient localization, including the trivial local decomposition group. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (L : ι → V →ₗ[K] W) (x : V)

def beforeQuotient : V →ₗ[K] (∀ i, W ⧸ (K ∙ L i x)) :=
  LinearMap.pi fun i => (K ∙ L i x).mkQ.comp (L i)

lemma before_ker : LinearMap.ker (beforeQuotient L x) = fiber L x := by
  ext y
  rw [LinearMap.mem_ker,funext_iff,mem_fiber]
  apply forall_congr'
  intro i
  change (K ∙ L i x).mkQ (L i y) = 0 ↔ _
  rw [← LinearMap.mem_ker,ker_mkQ,along_span]

def localization : (V ⧸ (K ∙ x)) →ₗ[K] (∀ i, W ⧸ (K ∙ L i x)) :=
  (K ∙ x).liftQ (beforeQuotient L x) (by rw [before_ker]; exact line_le L x)

theorem quotient_formula [FiniteDimensional K V] (hx : x ≠ 0) :
    finrank K (LinearMap.ker (localization L x)) = defect L x := by
  have a := (beforeQuotient L x).finrank_range_add_finrank_ker
  have b := (localization L x).finrank_range_add_finrank_ker
  have c := (K ∙ x).finrank_quotient_add_finrank
  rw [finrank_span_singleton hx] at c
  rw [before_ker,size_fiber L hx] at a
  unfold localization at b ⊢
  rw [range_liftQ] at b
  omega

end Gross
