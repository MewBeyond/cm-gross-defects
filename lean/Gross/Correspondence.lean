import Gross.Encode
import Gross.ChartDifferential

/-! The data coordinates fix the original entries. The chart contains only admissible rank bounds. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Submodule Finset CrossBlock

variable {S Z J H K : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H] [Field K]
    {B C : Matrix (S ⊕ Z) S K} {v a : S → K} {p : S}

namespace Index
variable (d : Index S J H)

omit [Fintype Z] in
lemma original {x : d.Data Z → K}
    (h : d.vert x = shift B (d.slope x)) (h' : d.horiz x = shift C (d.slope x)) :
    d.output x = entries B C := by
  funext i
  rcases i with ⟨i,j⟩|⟨i,j⟩
  · simp [output,entries,h,shift]
  · simp [output,entries,h',shift]

omit [Fintype Z] in
lemma identify (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    {x : d.Data Z → K} (he : d.output x = entries B C) :
    d.vert x = shift B (d.slope x) ∧ d.horiz x = shift C (d.slope x) := by
  have h : d.vert x = shift B (d.slope x) := by
    ext i j
    exact eq_sub_of_add_eq (congrFun he (.inl (i,j)))
  refine ⟨h,?_⟩
  ext i j
  cases i with
  | inl i => exact (congrFun (congrFun h (.inl j)) i).trans (overlap B C _ hc _ _)
  | inr i => simpa [shift,output,entries] using congrFun he (.inr (i,j))

lemma limits (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    {x : d.Data Z → K} (he : d.output x = entries B C) :
    d.vector x ∈ solution B (d.slope x) ∧
    d.k ≤ finrank K (solution B (d.slope x)) ∧ d.t ≤ finrank K (solution C (d.slope x)) := by
  obtain ⟨h,h'⟩ := d.identify hc he
  have hb := shift_size B (d.slope x)
  have hc' := shift_size C (d.slope x)
  rw [← h] at hb
  rw [← h'] at hc'
  have ha := rank_bound (d.vert x) d.f (d.coef x) (d.vertical x)
  have hd := rank_bound (d.horiz x) d.g (d.dual x) (d.horizontal x)
  have := spare_count d.hf
  have := spare_count d.hg
  refine ⟨?_,by unfold k; omega,by unfold t; omega⟩
  rw [solution,← shift_eq,← h,LinearMap.mem_ker]
  exact funext (d.relation x)

theorem counts (Z : Type) [Fintype Z] (hg : d.k ≤ d.t + Fintype.card Z) :
    Fintype.card d.Marks = d.k-1 ∧
    Fintype.card (d.Data Z) + price d.k d.t (Fintype.card Z) =
      Fintype.card (Keys S Z) + (Fintype.card S + (d.k-1)) := by
  have h1 := spare_count d.hf
  have h2 := spare_count d.hg
  have he := CrossBlock.count (Nat.add_comm _ _ |>.trans h1)
    (Nat.add_comm _ _ |>.trans h2) hg
  have hm : Fintype.card d.Marks = d.k-1 := by
    rw [Fintype.card_coe,card_erase_of_mem d.hp]
  refine ⟨hm,?_⟩
  simp only [Data,Hidden,Keys,Fix,Fintype.card_sum,Fintype.card_prod,hm,Fintype.card_coe]
  unfold k t
  rw [add_mul] at he
  omega

end Index

end Gross.Spectrum
