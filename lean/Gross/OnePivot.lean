import Gross.Exchange

/-! One diagonal choice. All still undecided positions are zero on the new vector. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

theorem Free.pick (hg : Free F M A C) (ha : V ⊆ A) (hu : U ⊆ C)
    (hb : B ⊆ V) (hw : B ⊆ W) (hu' : W ⊆ U)
    (hc : #W = #(V \ B) + 1) (hp : p ∈ B) :
    ∃ N v, Delta B M N ∧ Free F N A (C.erase p) ∧
      OnSet W v ∧ v p = 1 ∧ Zeros N V v ∧
      (∀ i ∈ W, v i ≠ 0) ∧ (∀ i ∈ A, i ∉ V → (N *ᵥ v) i ≠ 0) := by
  have ht := (sdiff_subset (s := V) (t := B)).trans ha
  obtain ⟨v,h,hv,hz⟩ := (hg.mono ht (hu'.trans hu)).relation hc (hw hp)
  have hr := hg.exchange B ht (hu'.trans hu) hc (hw hp) h hv hz
  have hn (i : I) (hi : i ∈ W) : v i ≠ 0 := by
    by_cases he : i = p
    · rw [he,hv]
      exact one_ne_zero
    exact hr.ne_zero (.inr (.inl ⟨i,mem_erase.mpr ⟨he,hi⟩⟩))
  refine ⟨adjust M B v,v,adjusts _ _ _,?_,h,hv,?_,hn,?_⟩
  · exact AlgebraicIndependent.comp hr Sum.inl Sum.inl_injective
  · intro i hi
    rw [adjusted]
    by_cases he : i ∈ B
    · rw [if_pos he,div_mul_cancel₀ _ (hn _ (hw he)),sub_self]
    rw [if_neg he,zero_mul,sub_zero,hz i (mem_sdiff.mpr ⟨hi,he⟩)]
  · intro i hi ho
    rw [adjusted,if_neg (fun h' => ho (hb h')),zero_mul,sub_zero]
    exact hr.ne_zero (.inr (.inr ⟨i,mem_sdiff.mpr ⟨hi,fun t => ho (mem_sdiff.mp t).1⟩⟩))

/-- All the column equations follow from those on C', on any subset of A. -/
def Compress (M : Matrix I I K) (A C C' : Finset I) :=
  ∀ y, OnSet A y → Zeros Mᵀ C' y → Zeros Mᵀ C y

lemma single (h : OnSet U v) (hp : v p = 1) (hz : Zeros M V v) :
    Compress M V U (U.erase p) := by
  intro y hy he i hi
  by_cases hn : i = p
  · subst i
    have e : y ⬝ᵥ (M *ᵥ v) = 0 := sum_eq_zero fun j _ => by
      by_cases hj : j ∈ V
      · rw [hz _ hj,mul_zero]
      rw [hy j hj,zero_mul]
    rw [dotProduct_mulVec,← mulVec_transpose] at e
    change (∑ j, (Mᵀ *ᵥ y) j * v j) = 0 at e
    rw [sum_eq_single p,hp,mul_one] at e
    · exact e
    · intro j _ hj
      by_cases ht : j ∈ U
      · rw [he j (mem_erase.mpr ⟨hj,ht⟩),zero_mul]
      rw [h _ ht,mul_zero]
    · exact fun g => (g (mem_univ p)).elim
  exact he i (mem_erase.mpr ⟨hn,hi⟩)

lemma Compress.rank (e : Compress M V U W) (hw : W ⊆ U) (ha : T ⊆ V) :
    (rect M T U).rank = (rect M T W).rank := by
  have he : LinearMap.ker (rect Mᵀ U T).mulVecLin =
      LinearMap.ker (rect Mᵀ W T).mulVecLin := by
    ext y
    rw [rect_kernel,rect_kernel]
    exact ⟨fun h i hi => h i (hw hi),e _ ((extend_on _ y).mono ha)⟩
  have h := (rect Mᵀ U T).mulVecLin.finrank_range_add_finrank_ker
  have h' := (rect Mᵀ W T).mulVecLin.finrank_range_add_finrank_ker
  rw [he] at h
  rw [← transpose_rank,← transpose_rank M T W]
  exact Nat.add_right_cancel (h.trans h'.symm)

end Gross.Sweep
