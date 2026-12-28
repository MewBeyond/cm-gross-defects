import Gross.Taylor
import Gross.Relations

/-! Strict differentiability and functoriality on the chart. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix
variable {S Z J H K : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H]
  [NontriviallyNormedField K]

namespace Index

variable (d : Index S J H)

lemma t_coef (s : S) (j : J) :
    Taylor (fun x : d.Data Z → K => d.coef x s j) (fun x => d.coef x s j) := by
  unfold coef
  by_cases hs : s ∈ spare d.f
  · simp only [dif_pos hs]
    exact Taylor.coord _
  simp only [dif_neg hs]
  by_cases hj : d.f j = s
  · simp only [if_pos hj]; exact Taylor.one
  simp only [if_neg hj]; exact Taylor.zero

lemma t_dual (s : S) (h : H) :
    Taylor (fun x : d.Data Z → K => d.dual x s h) (fun x => d.dual x s h) := by
  unfold dual
  by_cases hs : s ∈ spare d.g
  · simp only [dif_pos hs]
    exact Taylor.coord _
  simp only [dif_neg hs]
  by_cases hj : d.g h = s
  · simp only [if_pos hj]; exact Taylor.one
  simp only [if_neg hj]; exact Taylor.zero

lemma t_mark (s : S) :
    Taylor (fun x : d.Data Z → K => d.mark x s) (fun x => d.mark x s) := by
  unfold mark
  by_cases hs : s ∈ (spare d.f).erase d.p
  · simp only [dif_pos hs]
    exact Taylor.coord _
  simp only [dif_neg hs]
  by_cases hj : s = d.p
  · simp only [if_pos hj]; exact Taylor.one
  simp only [if_neg hj]; exact Taylor.zero

lemma t_vector (s : S) :
    Taylor (fun x : d.Data Z → K => d.vector x s) (fun x => d.vector x s) := by
  unfold vector
  apply Taylor.add (d.t_mark s)
  apply Taylor.neg
  apply Taylor.sum
  intro j
  by_cases hj : d.f j = s
  · simp only [if_pos hj]
    apply Taylor.sum
    intro i
    exact (d.t_coef _ _).mul (d.t_mark _)
  simp only [if_neg hj]
  exact Taylor.zero

lemma t_vert (i : S ⊕ Z) (s : S) :
    Taylor (fun x : d.Data Z → K => d.vert x i s) (fun x => d.vert x i s) := by
  cases i with
  | inl i =>
    simp only [vert,Matrix.of_apply,Sum.elim_inl]
    apply Taylor.sum
    intro j
    apply Taylor.mul (d.t_coef _ _)
    apply Taylor.sum
    intro h
    exact (d.t_dual _ _).mul (Taylor.coord _)
  | inr z =>
    simp only [vert,Matrix.of_apply,Sum.elim_inr]
    apply Taylor.sum
    intro j
    exact (d.t_coef _ _).mul (Taylor.coord _)

lemma t_slope (s : S) :
    Taylor (fun x : d.Data Z → K => d.slope x s) (fun x => d.slope x s) :=
  Taylor.coord (I := d.Data Z) (.inl s)

lemma t_output (i : Keys S Z) :
    Taylor (fun x : d.Data Z → K => d.output x i) (fun x => d.output x i) := by
  rcases i with ⟨i,j⟩|⟨z,s⟩
  · simp only [output,Sum.elim_inl]
    apply Taylor.add (d.t_vert _ _)
    by_cases he : i = Sum.inl j
    · simp only [if_pos he]; exact d.t_slope _
    simp only [if_neg he]; exact Taylor.zero
  · simp only [output,Sum.elim_inr,horiz,Matrix.of_apply]
    apply Taylor.sum
    intro h
    exact (d.t_dual _ _).mul (Taylor.coord _)

end Index

end Gross.Spectrum
