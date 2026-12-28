import Gross.Cost

/-! Parameter counts for a low-rank matrix with and without
a prescribed full-support relation among its columns. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

open Finset
variable {K S T J : Type} [Field K] [Fintype S] [Fintype T]
  (M : Matrix T S K)

/-- Complement of a basis of columns. -/
def spare [Fintype J] (f : J → S) : Finset S := univ \ univ.image f

lemma spare_count [Fintype J] {f : J → S} (hf : Function.Injective f) :
    #(spare f) + Fintype.card J = Fintype.card S := by
  have h := card_le_univ (univ.image f)
  rw [card_image_of_injective _ hf,card_univ] at h
  rw [spare,card_sdiff_of_subset (subset_univ _),card_univ,card_image_of_injective _ hf,
    card_univ,Nat.sub_add_cancel h]

theorem columns :
    ∃ (J : Type) (inst : Fintype J), letI := inst; ∃ (f : J → S) (c : S → J → K),
      Function.Injective f ∧ Fintype.card J = M.rank ∧
      ∀ j i, (∑ k, c j k * M i (f k)) = M i j := by
  obtain ⟨J,f,hf,hs,hi⟩ := exists_linearIndependent' K M.col
  letI := @Fintype.ofFinite J hi.finite
  have h (j : S) : M.col j ∈ span K (Set.range (M.col ∘ f)) := by
    rw [hs]
    exact subset_span (Set.mem_range_self j)
  choose c hc using fun j => (Submodule.mem_span_range_iff_exists_fun K).mp (h j)
  refine ⟨J,inferInstance,f,c,hf,?_,fun j i => ?_⟩
  · rw [← finrank_span_eq_card hi,hs,← Matrix.rank_eq_finrank_span_cols]
  · have e := congrFun (hc j) i
    simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Function.comp_apply,
      Matrix.col_apply] using e

variable [Fintype J] (f : J → S) (c : S → J → K)

/-- Entries of the chosen columns and coefficients for the specified extras. -/
def packageCols (B : Finset S) : (T × J) ⊕ (B × J) → K :=
  Sum.elim (fun u => M u.1 (f u.2)) (fun u => c u.1 u.2)

omit [Fintype T] in
lemma unpack (hc : ∀ j i, (∑ k, c j k * M i (f k)) = M i j)
    (B : Finset S) (W : Subfield K) (hw : ∀ a, packageCols M f c B a ∈ W)
    (j : S) (h : j ∈ spare f → j ∈ B) (i : T) : M i j ∈ W := by
  have hv (k : J) : M i (f k) ∈ W := hw (.inl (i,k))
  by_cases hj : j ∈ spare f
  · rw [← hc j i]
    exact W.sum_mem fun k _ => W.mul_mem (hw (.inr (⟨j,h hj⟩,k))) (hv k)
  · have hmem : j ∈ univ.image f := by
      by_contra hn
      exact hj (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
    obtain ⟨k,_,rfl⟩ := mem_image.mp hmem
    exact hv k

omit [Fintype T] in
lemma last_entry (v : S → K) (hv : M.mulVecLin v = 0) (j : S) (h : v j ≠ 0)
    (W : Subfield K) (ht : ∀ i, v i ∈ W) (r : T)
    (hc : ∀ a, a ≠ j → M r a ∈ W) : M r j ∈ W := by
  have e : (∑ i, M r i * v i) = 0 := congrFun hv r
  rw [← sum_erase_add _ _ (mem_univ j), add_comm, add_eq_zero_iff_eq_neg] at e
  rw [← mul_div_cancel_right₀ (M r j) h,e]
  exact W.div_mem (W.neg_mem (W.sum_mem fun a ha =>
    W.mul_mem (hc a (mem_erase.mp ha).1) (ht a))) (ht j)

omit [Fintype T] in
lemma unpack_drop (hc : ∀ j i, (∑ k, c j k * M i (f k)) = M i j)
    (v : S → K) (hv : M.mulVecLin v = 0) (j : S) (h : v j ≠ 0)
    (W : Subfield K) (ht : ∀ i, v i ∈ W)
    (hw : ∀ a, packageCols M f c ((spare f).erase j) a ∈ W)
    (i : T) (a : S) : M i a ∈ W := by
  have ho (b : S) (hb : b ≠ j) : M i b ∈ W :=
    unpack M f c hc _ W hw b (fun e => mem_erase.mpr ⟨hb,e⟩) i
  by_cases ha : a = j
  · subst a
    exact last_entry M v hv j h W ht i ho
  exact ho a ha

end Gross
