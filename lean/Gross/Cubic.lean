import Gross.GridLift
import Mathlib.Tactic.Abel

/-! Project the perturbed square onto the prescribed left and right
kernels. The change only affects the second and third orders. -/

noncomputable section
namespace Gross.Bilateral

open Matrix
open scoped Classical
set_option autoImplicit false

variable {P I T R : Type} [Fintype P] [Fintype I] [Fintype T] [CommRing R]

structure Base (P I T R : Type) [Fintype P] [Fintype I] [Fintype T] [CommRing R] where
  N : Matrix P P R
  U : Matrix P I R
  V : Matrix T P R
  L : Matrix I P R
  G : Matrix P T R
  nu : N * U = 0
  vn : V * N = 0
  lu : L * U = 1
  vg : V * G = 1

structure Step (b : Base P I T R) (A : Matrix P P R) where
  H : Matrix P I R
  J : Matrix T P R
  nh : b.N * H = -(A * b.U)
  jn : J * b.N = -(b.V * A)
  lh : b.L * H = 0
  jg : J * b.G = 0

namespace Step

variable {b : Base P I T R} {A : Matrix P P R} (w : Step b A)

def right := b.U + w.H
def left := b.V + w.J
def matrix := (1 - b.G * w.left) * (b.N + A) * (1 - w.right * b.L)
def noise := w.matrix - (b.N + A)

lemma l_right : b.L * w.right = 1 := by
  rw [right,Matrix.mul_add,b.lu,w.lh,add_zero]

lemma left_g : w.left * b.G = 1 := by
  rw [left,Matrix.add_mul,b.vg,w.jg,add_zero]

lemma right_kernel : w.matrix * w.right = 0 := by
  have h : (1 - w.right * b.L) * w.right = 0 := by
    rw [Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc,w.l_right,Matrix.mul_one,sub_self]
  rw [matrix,Matrix.mul_assoc,h,Matrix.mul_zero]

lemma left_kernel : w.left * w.matrix = 0 := by
  have h : w.left * (1 - b.G * w.left) = 0 := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,w.left_g,Matrix.one_mul,sub_self]
  rw [matrix,← Matrix.mul_assoc,← Matrix.mul_assoc,h,Matrix.zero_mul,Matrix.zero_mul]

lemma right_defect : (b.N + A) * w.right = A * w.H := by
  rw [right,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,b.nu,w.nh,zero_add,
    neg_add_cancel_left]

lemma left_defect : w.left * (b.N + A) = w.J * A := by
  rw [left,Matrix.add_mul,Matrix.mul_add,Matrix.mul_add,b.vn,w.jn,zero_add,
    add_neg_cancel_left]

theorem expansion :
    w.noise = -(A * w.H * b.L) - b.G * (w.J * A) * (1 - w.right * b.L) := by
  rw [noise,matrix,Matrix.sub_mul,Matrix.one_mul,Matrix.mul_assoc b.G,w.left_defect,
    Matrix.sub_mul,Matrix.mul_sub (b.N+A),Matrix.mul_one,← Matrix.mul_assoc (b.N+A),
    w.right_defect]
  abel

end Step

omit [Fintype P] [Fintype T] in
lemma left_mem {S : Type} (J : Ideal R) (A : Matrix P I R)
    {B : Matrix I S R} (hb : ∀ i j, B i j ∈ J) (i : P) (j : S) : (A * B) i j ∈ J := by
  rw [Matrix.mul_apply]
  exact J.sum_mem fun k _ => J.mul_mem_left _ (hb k j)

omit [Fintype P] [Fintype T] in
lemma times_mem {S : Type} (J : Ideal R) {A : Matrix P I R} {B : Matrix I S R}
    (ha : ∀ i j, A i j ∈ J) (hb : ∀ i j, B i j ∈ J) (i : P) (j : S) :
    (A * B) i j ∈ J^2 := by
  rw [sq,Matrix.mul_apply]
  exact (J*J).sum_mem fun k _ => Ideal.mul_mem_mul (ha i k) (hb k j)

theorem noise_mem {b : Base P I T R} {A : Matrix P P R} (w : Step b A)
    (J : Ideal R) (ha : ∀ i j, A i j ∈ J) (hh : ∀ i j, w.H i j ∈ J)
    (hj : ∀ i j, w.J i j ∈ J) (i j : P) : w.noise i j ∈ J^2 := by
  rw [w.expansion,Matrix.sub_apply,Matrix.neg_apply]
  exact (J^2).sub_mem ((J^2).neg_mem
    (Grid.product_mem _ (times_mem J ha hh) b.L _ _))
    (Grid.product_mem _ (left_mem _ b.G (times_mem J hj ha)) _ _ _)

end Gross.Bilateral
