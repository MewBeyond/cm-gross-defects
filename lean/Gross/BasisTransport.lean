import Gross.Cubic
import Gross.ExtendBasis
import Mathlib.Data.Matrix.Block

/-! Separate changes of coordinates on source and target, extended
by the identity on the extra places. -/

noncomputable section
namespace Gross.Bilateral

open Matrix
open scoped Classical
set_option autoImplicit false

variable {P S I T Z F : Type} [Fintype P] [Fintype S] [CommRing F]

def extend (Z : Type) (M : Matrix P S F) : Matrix (P ⊕ Z) (S ⊕ Z) F :=
  Matrix.fromBlocks M 0 0 1

variable [Fintype Z] [Fintype I] [Fintype T]

namespace Completion

def dual (X : Completion P S F) : Completion P S F :=
  ⟨X.Yᵀ,X.Xᵀ,by rw [← transpose_mul,X.xy,transpose_one],
    by rw [← transpose_mul,X.yx,transpose_one]⟩

def extendBy (X : Completion P S F) (Z : Type) [Fintype Z] :
    Completion (P ⊕ Z) (S ⊕ Z) F where
  X := extend Z X.X
  Y := extend Z X.Y
  xy := by simp [extend,fromBlocks_multiply,X.xy,fromBlocks_one]; ext; simp [Matrix.one_apply]
  yx := by simp [extend,fromBlocks_multiply,X.yx,fromBlocks_one]; ext; simp [Matrix.one_apply]

end Completion

namespace Base

variable (b : Base P I T F) (X Y : Completion P S F)

def turn : Base S I T F where
  N := Y.X * b.N * X.Y
  U := X.X * b.U
  V := b.V * Y.Y
  L := b.L * X.Y
  G := Y.X * b.G
  nu := by rw [Matrix.mul_assoc,← Matrix.mul_assoc X.Y,X.yx,Matrix.one_mul,Matrix.mul_assoc,
    b.nu,Matrix.mul_zero]
  vn := by rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc b.V,Y.yx,
    Matrix.mul_one,b.vn,Matrix.zero_mul]
  lu := by rw [Matrix.mul_assoc,← Matrix.mul_assoc X.Y,X.yx,Matrix.one_mul,b.lu]
  vg := by rw [Matrix.mul_assoc,← Matrix.mul_assoc Y.Y,Y.yx,Matrix.one_mul,b.vg]

def liftStep (D : Matrix S S F) (w : Step b (Y.Y * D * X.X)) :
    Step (b.turn X Y) D where
  H := X.X * w.H
  J := w.J * Y.Y
  nh := by
    change Y.X * b.N * X.Y * (X.X * w.H) = -(D * (X.X * b.U))
    rw [Matrix.mul_assoc,← Matrix.mul_assoc X.Y,X.yx,Matrix.one_mul,Matrix.mul_assoc,w.nh,
      Matrix.mul_neg,← Matrix.mul_assoc,← Matrix.mul_assoc,← Matrix.mul_assoc,Y.xy,Matrix.one_mul,
      Matrix.mul_assoc]
  jn := by
    change w.J * Y.Y * (Y.X * b.N * X.Y) = -(b.V * Y.Y * D)
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc w.J,Y.yx,Matrix.mul_one,w.jn,
      Matrix.neg_mul,Matrix.mul_assoc,Matrix.mul_assoc _ X.X,X.xy,Matrix.mul_one,Matrix.mul_assoc]
  lh := by
    change b.L * X.Y * (X.X * w.H) = 0
    rw [Matrix.mul_assoc,← Matrix.mul_assoc X.Y,X.yx,Matrix.one_mul,w.lh]
  jg := by
    change w.J * Y.Y * (Y.X * b.G) = 0
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Y.Y,Y.yx,Matrix.one_mul,w.jg]

end Base

omit [Fintype S] [Fintype I] in
lemma push_top (M : Matrix S P F) (B : Matrix (P ⊕ Z) I F) (i : S) (j : I) :
    (extend Z M * B) (.inl i) j = ∑ a, M i a * B (.inl a) j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [extend]

omit [Fintype S] [Fintype I] in
lemma push_bot (M : Matrix S P F) (B : Matrix (P ⊕ Z) I F) (i : Z) (j : I) :
    (extend Z M * B) (.inr i) j = B (.inr i) j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [extend,Matrix.one_apply,ite_mul]

omit [Fintype S] [Fintype I] in
lemma pull_top (M : Matrix P S F) (B : Matrix I (P ⊕ Z) F) (i : I) (j : S) :
    (B * extend Z M) i (.inl j) = ∑ a, B i (.inl a) * M a j := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [extend]

omit [Fintype S] [Fintype I] in
lemma pull_bot (M : Matrix P S F) (B : Matrix I (P ⊕ Z) F) (i : I) (j : Z) :
    (B * extend Z M) i (.inr j) = B i (.inr j) := by
  rw [Matrix.mul_apply,Fintype.sum_sum_type]
  simp [extend,Matrix.one_apply,mul_ite]

end Gross.Bilateral
