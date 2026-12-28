import Gross.Localization
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! The decomposition subgroups in the linear dual.
This quotient is the dimension used for arithmetic semisimplicity. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {I K V W : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] (L : I → V →ₗ[K] W) (x : V)

def decomposition (i : I) : Submodule K (Dual K V) := LinearMap.range (L i).dualMap

def perpendicular : Submodule K (Dual K V) := (K ∙ x).dualAnnihilator

def relations : Submodule K (Dual K V) :=
  ⨆ i, perpendicular (K := K) x ⊓ decomposition L i

def quotientRank {U : Type*} [AddCommGroup U] [Module K U] (D : Submodule K U) :=
  finrank K (U ⧸ D)

def decompositionRank :=
  quotientRank (K := K) (U := ↥(perpendicular (K := K) x))
    ((relations L x).submoduleOf (perpendicular (K := K) x))

theorem annihilates_iff {U : Type*} [AddCommGroup U] [Module K U] (u : U)
    (f : Dual K U) : f ∈ (K ∙ u).dualAnnihilator ↔ f u = 0 := by
  rw [← SetLike.mem_coe,coe_dualAnnihilator_span,Set.mem_setOf_eq,Set.singleton_subset_iff]
  exact LinearMap.mem_ker

theorem coannihilator : (relations L x).dualCoannihilator = fiber L x := by
  rw [relations,dualCoannihilator_iSup_eq]
  ext y
  rw [Submodule.mem_iInf,mem_fiber]
  apply forall_congr'
  intro i
  rw [mem_dualCoannihilator,along_span]
  constructor
  · intro h
    rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := K ∙ L i x),
      mem_dualCoannihilator]
    intro f hf
    exact h ((L i).dualMap f) ⟨(annihilates_iff x _).mpr ((annihilates_iff (L i x) f).mp hf),f,rfl⟩
  · intro hy f hf
    obtain ⟨hf,g,rfl⟩ := hf
    have he : g ∈ (K ∙ L i x).dualAnnihilator :=
      (annihilates_iff (L i x) g).mpr ((annihilates_iff x ((L i).dualMap g)).mp hf)
    exact (mem_dualAnnihilator _).mp he (L i y) hy

theorem decomposition_formula [FiniteDimensional K V] (hx : x ≠ 0) :
    decompositionRank L x = defect L x := by
  have h : relations L x ≤ perpendicular (K := K) x := iSup_le fun i => inf_le_left
  have he := Submodule.finrank_quotient_add_finrank (R := K) (M := ↥(perpendicular (K := K) x))
    ((relations L x).submoduleOf (perpendicular (K := K) x))
  rw [(Submodule.submoduleOfEquivOfLe h).finrank_eq] at he
  have hu := Subspace.finrank_add_finrank_dualCoannihilator_eq (relations L x)
  rw [coannihilator,size_fiber L hx] at hu
  have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq (K ∙ x)
  rw [finrank_span_singleton hx] at hn
  change 1 + finrank K (perpendicular (K := K) x) = _ at hn
  unfold decompositionRank quotientRank
  omega

end Gross
