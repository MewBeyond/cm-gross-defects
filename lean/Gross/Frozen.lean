import Gross.Rational

/-! A specified list of slopes may be fixed in the relative algebraic closure of the base field. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M : Matrix I I K} {V U W : Finset I}

lemma diagonal_independent (hg : Generic F M) (c : I → K) (h : ∀ i, c i ∈ known F ∅) :
    Generic F (M - diagonal c) := by
  apply Costs.independent
  intro J inst g he
  apply independent_cost hg J g
  rintro ⟨i,j⟩
  have hm : M i j - diagonal c i j ∈ known F (Set.range g) := he (i,j)
  have hd : diagonal c i j ∈ known F (Set.range g) := by
    rw [diagonal_apply]
    split
    · exact known_mono (Set.empty_subset _) (h i)
    · exact (known F _).zero_mem
  simpa using (known F _).add_mem hm hd

theorem frozen [CharZero K] (hg : Generic F M) (hu : U ⊆ V) (hw : W ⊆ U)
    (z l r : ℕ) (hz : #V = #U + z) (ha : allowed z l r) (hs : bound z l r ≤ #W)
    (c : I → K) (h : ∀ i ∈ U \ W, c i ∈ known F ∅) :
    ∃ H : Submodule K (I → K), FamilyOn M V U (max r (l-z)) (max r (l+z)) H ∧
      ∀ x ∈ H, ∀ i ∈ U \ W, (M *ᵥ x) i = c i * x i := by
  let d := fun i => if i ∈ U \ W then c i else 0
  have hd (i) : d i ∈ known F ∅ := by
    unfold d
    split
    · exact h _ ‹_›
    · exact (known F ∅).zero_mem
  have he : Delta U M (M - diagonal d) := by
    intro i j hij
    rw [Matrix.sub_apply,diagonal_apply]
    by_cases h' : i = j
    · have hi := hij.resolve_left (not_not.mpr h')
      simp [d,h',show j ∉ U from h' ▸ hi]
    rw [if_neg h',sub_zero]
  obtain ⟨N,hN,hh,h1,h2⟩ :=
    rectangles (diagonal_independent hg d hd) hu hw z l r hz ha hs
  have ha' := he.trans hN (Subset.refl _) hw
  refine ⟨_,family_of_rectangles hg hu ha' hh (by unfold allowed at ha; omega) h1 h2,?_⟩
  intro x hx i hi
  have e := hx.2 i (hu (mem_sdiff.mp hi).1)
  rw [hN.outside x (mem_sdiff.mp hi).2,Matrix.sub_mulVec,Pi.sub_apply,mulVec_diagonal] at e
  simpa only [d,if_pos hi] using sub_eq_zero.mp e

end Gross.Sweep
