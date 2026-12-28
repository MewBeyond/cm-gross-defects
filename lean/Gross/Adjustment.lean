import Gross.Pivot
import Mathlib.Tactic.Abel

/-! A degree-two deformation of a matrix with a marked kernel vector.
All identities up to specialization hold over a commutative ring. -/

noncomputable section
namespace Gross
namespace Grid

open Matrix Finset
open scoped Classical
set_option autoImplicit false

abbrev Data (I Z A B R : Type) := Matrix (Row I Z A B) (Col I Z A B) R
abbrev BasisRows (I Z A B R : Type) := Matrix (Col I Z A B) I R

variable {I Z A B R : Type} [CommRing R] [Fintype I] [Fintype Z] [Fintype A] [Fintype B]
variable (o : I) (D : Data I Z A B R)

def diagUp (d : Col I Z A B → R) : Data I Z A B R :=
  Matrix.of fun r c => if r = Sum.inl c then d c else 0

def slopes : Col I Z A B → R
  | .inl (j,i) => ∑ t, (D * (unitRows o : BasisRows I Z A B R)) (.inl (.inl (j,t))) i
  | .inr (.inl _) => 0
  | .inr (.inr b) => ∑ t, (D * (unitRows o : BasisRows I Z A B R)) (.inl (.inr (.inr b))) t

def tangent : Data I Z A B R := D - diagUp (slopes o D)

lemma tangent_row (s : Col I Z A B) (i : I) :
    (tangent o D * (unitRows o : BasisRows I Z A B R)) (.inl s) i =
    (D * (unitRows o : BasisRows I Z A B R)) (.inl s) i - (if label o s = i then slopes o D s else 0) := by
  rw [tangent,Matrix.sub_mul,Matrix.sub_apply]
  congr 1
  rw [Matrix.mul_apply,Finset.sum_eq_single s]
  · simp [diagUp,unitRows]
  · intro c _ hc
    simp [diagUp,Ne.symm hc]
  · simp

lemma tangent_sum (j : I ⊕ Z) (i : I) :
    (∑ t, (tangent o D * (unitRows o : BasisRows I Z A B R)) (.inl (.inl (j,t))) i) = 0 := by
  simp_rw [tangent_row,sum_sub_distrib]
  simp [label,slopes]

def correction : BasisRows I Z A B R :=
  Matrix.of fun s i => - insertRow o (fun r => (tangent o D * (unitRows o : BasisRows I Z A B R)) r i) s

@[simp] lemma correction_pivot (i j : I) : correction o D (pivot i) j = 0 := by
  simp [correction]

theorem linear_cancel : (base o : Data I Z A B R) * correction o D = -(tangent o D * (unitRows o : BasisRows I Z A B R)) := by
  ext r i
  rw [Matrix.mul_apply]
  simp only [correction,of_apply,mul_neg,sum_neg_distrib,
    Matrix.neg_apply]
  rw [base_insert o _ (fun j => tangent_sum o D j i)]

def basisChange : BasisRows I Z A B R := unitRows o + correction o D

theorem normalized :
    (select : Matrix I (Col I Z A B) R) * basisChange o D = (1 : Matrix I I R) := by
  ext i j
  rw [left_select,basisChange,Matrix.add_apply,unitRows_pivot,
    correction_pivot,add_zero,Matrix.one_apply]

def tail : Data I Z A B R := -(tangent o D * correction o D * (select : Matrix I (Col I Z A B) R))

def transform : Data I Z A B R := base o + D + tail o D

theorem cancel :
    (transform o D - diagUp (slopes o D)) * basisChange o D = 0 := by
  have he : transform o D - diagUp (slopes o D) =
      (base o + tangent o D) - tangent o D * correction o D * (select : Matrix I (Col I Z A B) R) := by
    unfold transform tail tangent
    abel
  rw [he,Matrix.sub_mul,Matrix.mul_assoc _ select,normalized,Matrix.mul_one,
    basisChange,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,base_unit,linear_cancel]
  abel

def marked : Col I Z A B → R := fun s => ∑ i, basisChange o D s i

lemma marked_pivot (i : I) : marked o D (pivot i) = 1 := by
  simp [marked,basisChange,unitRows_pivot]

lemma marked_fixed (b : B) : marked o D (.inr (.inr b)) = 1 := by
  let s : Col I Z A B := .inr (.inr b)
  have he : (∑ i, (tangent o D * (unitRows o : BasisRows I Z A B R)) (.inl s) i) = 0 := by
    simp_rw [tangent_row,sum_sub_distrib]
    simp [s,slopes]
  have hs : (∑ i, correction o D s i) = 0 := by
    change (∑ i, -(tangent o D * (unitRows o : BasisRows I Z A B R)) (.inl s) i) = 0
    rw [sum_neg_distrib,he,neg_zero]
  change (∑ i, (unitRows o s i + correction o D s i)) = 1
  rw [sum_add_distrib,hs,add_zero]
  simp [unitRows]

omit [Fintype Z] [Fintype A] [Fintype B] in
lemma unit_sum (s : Col I Z A B) : (∑ i, (unitRows o s i : R)) = 1 := by
  simp [unitRows]

end Grid
end Gross
