import Gross.Axes

/-! The second set of cells is read off directly. The contribution
from these cells is then subtracted in the first set. -/

noncomputable section
namespace Gross.Bilateral.Shape

open Matrix
open scoped Classical
set_option autoImplicit false

variable (d : Shape) {A B F : Type} [Field F]

variable (a : Fin d.m → Fin d.k → F) (b : Fin d.t → Fin d.ell → F) (v : B → F)

def extras (i : Fin d.m) (j : Fin d.k) : F :=
  ∑ c : Fin d.t × Fin d.ell, (if d.tin c.1 = i then 1 else 0) *
    b c.1 c.2 * (if d.firstK = j then 1 else 0)

def assign : d.Cell A B → F
  | .inl (.inl (i,j)) => a i j - d.extras b i j
  | .inl (.inr (i,j)) => b i j
  | .inr (.inl _) => 0
  | .inr (.inr j) => v j

variable [Fintype A] [Fintype B]

def diagonalImage (x : d.Cell A B → F) (i : Fin d.m) (j : Fin d.n) :=
  ∑ c, d.rowBlock c i * x c * d.colBlock c j

theorem first (i : Fin d.m) (j : Fin d.k) :
    d.diagonalImage (A := A) (d.assign a b v) i (d.kin j) = a i j := by
  have ne (l : Fin d.ell) : d.above l ≠ d.kin j := Ne.symm (d.distinct _ _)
  rw [diagonalImage,Fintype.sum_sum_type,Fintype.sum_sum_type]
  have main :
      (∑ c : Fin d.m × Fin d.k, d.rowBlock (.inl (.inl c) : d.Cell A B) i *
        d.assign a b v (.inl (.inl c) : d.Cell A B) *
        d.colBlock (.inl (.inl c) : d.Cell A B) (d.kin j)) =
        a i j - d.extras b i j := by
    simp [Fintype.sum_prod_type,rowBlock,colBlock,assign,d.kin_inj.eq_iff,ite_mul,mul_ite]
  rw [main]
  simp only [rowBlock,colBlock,of_apply,assign,if_neg (ne _),d.kin_inj.eq_iff,add_zero,
    zero_mul,Finset.sum_const_zero]
  exact sub_add_cancel _ _

theorem second (i : Fin d.t) (j : Fin d.ell) :
    d.diagonalImage (A := A) (d.assign a b v) (d.tin i) (d.above j) = b i j := by
  have ne (u : Fin d.k) : d.kin u ≠ d.above j := d.distinct _ _
  simp [diagonalImage,Fintype.sum_sum_type,Fintype.sum_prod_type,rowBlock,colBlock,
    assign,ne,d.tin_inj.eq_iff,d.above_inj.eq_iff,ite_mul,mul_ite]

end Gross.Bilateral.Shape
