import Gross.Rectangles

/-! Full rank over the given field. A square minor also gives a normalized relation. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

lemma Free.kill (h : Free F M A C) (hc : #C ≤ #A)
    (hy : OnSet C y) (hz : Zeros M A y) : y = 0 := by
  obtain ⟨V,hv,ht⟩ := exists_subset_card_eq hc
  let e : V ≃ C := Fintype.equivOfCardEq (by simpa using ht)
  let g := (h.mono hv (Subset.refl C)).square e
  have he : (fun j : V => y (e j)) = 0 := by
    apply g.injective
    rw [map_zero]
    ext i
    change (∑ j : V, M i.val (e j).val * y (e j).val) = 0
    exact (e.sum_comp (fun j => M i.val j.val * y j.val)).trans
      ((row M hy i.val).symm.trans (hz _ (hv i.2)))
  funext i
  by_cases hi : i ∈ C
  · obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
    have ha : y (e j) = 0 := congrFun he j
    rwa [hj] at ha
  exact hy _ hi

lemma Free.tall (h : Free F M A C) (hc : #C ≤ #A) :
    (rect M A C).rank = #C := by
  have hg : Function.Injective (rect M A C).mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    have e := h.kill hc (extend_on C u) ((rect_kernel u).mp hu)
    rw [mem_bot]
    funext i
    exact (extend_sub u i).symm.trans (congrFun e i)
  rw [Matrix.rank,LinearMap.finrank_range_of_inj hg,finrank_pi,Fintype.card_coe]

omit [Fintype I] in
lemma transpose_rank (M : Matrix I I K) (A C : Finset I) :
    (rect Mᵀ C A).rank = (rect M A C).rank := Matrix.rank_transpose _

lemma Free.full (h : Free F M A C) : (rect M A C).rank = min #A #C := by
  by_cases hc : #C ≤ #A
  · rw [min_eq_right hc]
    exact h.tall hc
  have hl := le_of_not_ge hc
  rw [min_eq_left hl,← transpose_rank]
  exact h.transpose.tall hl

theorem Free.relation (h : Free F M T W) (hc : #W = #T + 1) (hp : p ∈ W) :
    ∃ v, OnSet W v ∧ v p = 1 ∧ Zeros M T v := by
  have he := (rect M T W).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,h.full,finrank_pi,Fintype.card_coe] at he
  obtain ⟨u,hu,hne⟩ := findOutside (S := (⊥ : Submodule K (W → K)))
    (T := LinearMap.ker (rect M T W).mulVecLin) (by rw [finrank_bot]; omega)
  rw [mem_bot] at hne
  let v := extend W u
  have hv : OnSet W v := extend_on _ _
  have hz := (rect_kernel u).mp hu
  have hn : v p ≠ 0 := by
    intro e
    have hw : OnSet (W.erase p) v := by
      intro i hi
      by_cases hi' : i = p
      · rwa [hi']
      exact hv i fun g => hi (mem_erase.mpr ⟨hi',g⟩)
    have hy := (h.mono (Subset.refl T) (erase_subset p W)).kill
      (by rw [card_erase_of_mem hp]; omega) hw hz
    exact hne (funext fun i => (extend_sub u i).symm.trans (congrFun hy i))
  refine ⟨(v p)⁻¹ • v,fun i hi => ?_,inv_mul_cancel₀ hn,fun i hi => ?_⟩
  · simp [hv i hi]
  · rw [Matrix.mulVec_smul,Pi.smul_apply,hz i hi,smul_zero]

end Gross.Sweep
