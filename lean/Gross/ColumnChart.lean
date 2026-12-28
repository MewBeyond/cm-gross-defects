import Gross.RigidChart

/-! Choosing a frame outside one prescribed column, and reconstruction bounds in a frame. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Submodule Finset

variable {S R J W K : Type} [Fintype S] [Fintype R] [Fintype J] [Field K]

structure Frame (M : Matrix R S K) (f : J → S) (a : S → J → K) : Prop where
  piv : Pivots M f
  inj : Function.Injective f
  size : Fintype.card J = M.rank
  eq : ∀ j i, (∑ k, a j k * M i (f k)) = M i j

theorem frame (M : Matrix R S K) (e : W → S) (he : Function.Injective e)
    (hs : ∀ j, M.col j ∈ span K (Set.range (M.col ∘ e))) :
    ∃ (J : Type) (inst : Fintype J), letI := inst; ∃ (f : J → S) (a : S → J → K),
      Frame M f a ∧ ∀ j, f j ∈ Set.range e := by
  obtain ⟨J,g,hg,h,hi⟩ := exists_linearIndependent' K (M.col ∘ e)
  letI := @Fintype.ofFinite J hi.finite
  let f := e ∘ g
  have hh : span K (Set.range (M.col ∘ f)) = span K (Set.range M.col) := by
    refine le_antisymm (span_mono (Set.range_comp_subset_range _ _)) ?_
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact h.symm ▸ hs j
  have h' (j) : M.col j ∈ span K (Set.range (M.col ∘ f)) := by
    rw [hh]
    exact subset_span (Set.mem_range_self j)
  choose a ha using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (h' j)
  refine ⟨J,inferInstance,f,a,⟨?_,he.comp hg,?_,?_⟩,fun j => ⟨g j,rfl⟩⟩
  · intro c hc
    apply Fintype.linearIndependent_iff.mp hi
    ext i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Matrix.col_apply,Pi.zero_apply] using hc i
  · change LinearIndependent K (M.col ∘ f) at hi
    rw [← finrank_span_eq_card hi,hh,← Matrix.rank_eq_finrank_span_cols]
  · intro j i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Matrix.col_apply] using congrFun (ha j) i

omit [Fintype R] in
lemma omit_column (M : Matrix R S K) (p : S) (x : S → K)
    (hx : x p = 1) (hz : M.mulVecLin x = 0) :
    ∀ j, M.col j ∈ span K (Set.range (M.col ∘ (Subtype.val : {i // i ≠ p} → S))) := by
  let U := span K (Set.range (M.col ∘ (Subtype.val : {i // i ≠ p} → S)))
  have h (i) (hi : i ≠ p) : M.col i ∈ U := subset_span ⟨⟨i,hi⟩,rfl⟩
  intro j
  by_cases hj : j = p
  · subst j
    have e : ∑ i, x i • M.col i = 0 := by
      funext i
      simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Matrix.col_apply,Pi.zero_apply]
      simp_rw [mul_comm (x _)]
      exact congrFun hz i
    rw [← sum_erase_add _ _ (mem_univ p),hx,one_smul,add_comm,add_eq_zero_iff_eq_neg] at e
    rw [e]
    exact U.neg_mem (U.sum_mem fun i hi => U.smul_mem _ (h i (mem_erase.mp hi).1))
  exact h j hj

lemma rank_bound (M : Matrix R S K) (f : J → S) (c : S → J → K)
    (h : ∀ j i, (∑ k, c j k * M i (f k)) = M i j) : M.rank ≤ Fintype.card J := by
  rw [Matrix.rank_eq_finrank_span_cols]
  refine le_trans (finrank_mono ?_) (finrank_range_le_card (R := K) (M.col ∘ f))
  apply span_le.mpr
  rintro _ ⟨j,rfl⟩
  apply (Submodule.mem_span_range_iff_exists_fun K).mpr
  refine ⟨c j,?_⟩
  funext i
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
    Matrix.col_apply] using h j i

end Gross.Spectrum
