import Gross.Indices

/-! The chart enforces both linear dependences and one normalized relation. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Finset
variable {S Z J H K R : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H]
  [Field K] [CommRing R]

namespace Index

variable (d : Index S J H) (x : d.Data Z → R)

omit [Fintype Z] in
lemma basis (j i : J) : d.coef x (d.f j) i = if i = j then 1 else 0 := by
  rw [coef,dif_neg (not_extra _ _),d.hf.eq_iff]

omit [Fintype Z] in
lemma dual_basis (j i : H) : d.dual x (d.g j) i = if i = j then 1 else 0 := by
  rw [dual,dif_neg (not_extra _ _),d.hg.eq_iff]

omit [Fintype Z] in
lemma at_col (s : S) (j : J) :
    d.vert x (.inl s) (d.f j) = ∑ h, d.dual x s h * d.core x j h := by
  simp [vert,basis,ite_mul]

omit [Fintype Z] in
lemma at_row (s : S) (h : H) :
    d.horiz x (.inl s) (d.g h) = ∑ j, d.coef x s j * d.core x j h := by
  simp [horiz,vert,dual_basis,ite_mul]

omit [Fintype Z] in
lemma get_core (j : J) (h : H) : d.vert x (.inl (d.g h)) (d.f j) = d.core x j h := by
  rw [at_col]
  simp [dual_basis,ite_mul]

omit [Fintype Z] in
lemma get_bottom (z : Z) (j : J) : d.vert x (.inr z) (d.f j) = d.bottom x z j := by
  simp [vert,basis,ite_mul]

omit [Fintype Z] in
lemma get_right (z : Z) (h : H) : d.horiz x (.inr z) (d.g h) = d.right x z h := by
  simp [horiz,dual_basis,ite_mul]

omit [Fintype Z] in
lemma vertical (s : S) (i : S ⊕ Z) :
    (∑ j, d.coef x s j * d.vert x i (d.f j)) = d.vert x i s := by
  cases i with
  | inl i => simp only [at_col]; rfl
  | inr z => simp only [get_bottom]; rfl

omit [Fintype Z] in
lemma horizontal (s : S) (i : S ⊕ Z) :
    (∑ h, d.dual x s h * d.horiz x i (d.g h)) = d.horiz x i s := by
  cases i with
  | inl i =>
    simp only [at_row]
    change _ = ∑ j, d.coef x i j * (∑ h, d.dual x s h * d.core x j h)
    simp only [Finset.mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun h _ => mul_left_comm _ _ _
  | inr z => simp only [get_right]; rfl

omit [Fintype Z] in
lemma vector_extra (i : S) (hi : i ∈ spare d.f) : d.vector x i = d.mark x i := by
  have h (j : J) : d.f j ≠ i := fun e => not_extra _ _ (e.symm ▸ hi)
  simp [vector,h]

omit [Fintype Z] in
lemma vector_one : d.vector x d.p = 1 := by
  rw [vector_extra _ _ _ d.hp]
  simp [mark]

omit [Fintype Z] in
lemma vector_basis (j : J) :
    d.vector x (d.f j) = -(∑ i : spare d.f, d.coef x i j * d.mark x i) := by
  have hn : d.f j ≠ d.p := fun e => not_extra _ _ (e.symm ▸ d.hp)
  have he : d.mark x (d.f j) = 0 := by simp [mark,hn,not_extra]
  simp [vector,he,d.hf.eq_iff]

omit [Fintype Z] in
lemma relation (i : S ⊕ Z) : (∑ s, d.vert x i s * d.vector x s) = 0 := by
  rw [split_sum d.f d.hf]
  simp_rw [vector_basis,mul_neg,Finset.mul_sum]
  rw [sum_neg_distrib,sum_comm]
  apply neg_add_eq_zero.mpr
  refine sum_congr rfl fun s _ => ?_
  rw [vector_extra _ _ _ s.2,← d.vertical x s i,Finset.sum_mul]
  exact sum_congr rfl fun _ _ => by ring

end Index

end Gross.Spectrum
