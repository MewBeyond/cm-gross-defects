import Gross.FormRows
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! An explicit stability test for a quadratic obstruction. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
open Finset

variable {n : ℕ}

def radiusWeight (a b c d : ℤ) : ℤ := 20000*|a+b| + |c+d|

def dominant (A E : Fin n → List ℤ) (i : Fin n) : Bool :=
  decide (((List.finRange n).map fun j =>
    radiusWeight (entry (A i) j) (entry (A j) i)
      (entry (E i) j) (entry (E j) i)).sum < 80000*entry (A i) i)

lemma bilinear (x y a b : ℝ) :
    0 ≤ 2*(a*x*y-b*|x| * |y|)+(|a|+|b|)*(x^2+y^2) := by
  have h := neg_abs_le (a*x*y)
  rw [abs_mul,abs_mul] at h
  have l := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self b) (abs_nonneg x)) (abs_nonneg y)
  have t := mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) (sq_nonneg (|x|-|y|))
  rw [sub_sq,sq_abs,sq_abs] at t
  linarith

lemma bilinear_diag (x a b : ℝ) :
    8*a*x^2 ≤ 2*((a+a)*x*x-(b+b)*|x| * |x|)+(|a+a|+|b+b|)*(x^2+x^2) := by
  have u := mul_le_mul_of_nonneg_right (le_abs_self (a+a)) (sq_nonneg x)
  have v := mul_le_mul_of_nonneg_right (le_abs_self (b+b)) (sq_nonneg x)
  rw [mul_assoc (b+b),← sq |x|,sq_abs]
  linarith

def total (A : Fin n → List ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * eval (A i) x

lemma total_eq (A : Fin n → List ℤ) (x : Fin n → ℝ) :
    total A x = ∑ i, ∑ j, (entry (A i) j : ℝ)*x i*x j := by
  simp only [total,eval,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem margin (A E : Fin n → List ℤ) (h : ∀ i, dominant A E i = true)
    (x : Fin n → ℝ) (hx : x ≠ 0) :
    total E (fun i => |x i|) < 20000*total A x := by
  let a (i j : Fin n) : ℝ := 20000*(entry (A i) j : ℝ)
  let b (i j : Fin n) : ℝ := entry (E i) j
  let w (i j : Fin n) := |a i j + a j i| + |b i j + b j i|
  let g (i j : Fin n) := a i j*x i*x j - b i j*|x i| * |x j|
  let u (i j : Fin n) := w i j*x i^2
  let r (i : Fin n) := 4*a i i*x i^2
  have row (i : Fin n) : ∑ j, w i j < 4*a i i := by
    have hl := of_decide_eq_true (h i)
    rw [← Fin.sum_univ_def] at hl
    have hr := (Int.cast_lt (R := ℝ)).mpr hl
    push_cast [radiusWeight] at hr
    dsimp only [w,a,b]
    simp_rw [← mul_add (20000 : ℝ), abs_mul]
    norm_num
    convert hr using 1
    ring
  have point (i j : Fin n) : (if i = j then 2*r i else 0) ≤
      2*(g i j + g j i) + (u i j + u j i) := by
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      dsimp only [r,g,u,w]
      linarith [bilinear_diag (x i) (a i i) (b i i)]
    rw [if_neg he]
    have hw : w j i = w i j := by simp only [w,add_comm (a j i),add_comm (b j i)]
    dsimp only [u]
    rw [hw]
    dsimp only [g,w]
    linarith [bilinear (x i) (x j) (a i j + a j i) (b i j + b j i)]
  have upper : ∑ i, ∑ j, u i j < ∑ i, r i := by
    obtain ⟨k,hk⟩ : ∃ i, x i ≠ 0 := by
      by_contra! ha
      exact hx (funext ha)
    simp only [u,← Finset.sum_mul,r]
    exact Finset.sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_right (row i).le (sq_nonneg (x i)))
      ⟨k,mem_univ k,mul_lt_mul_of_pos_right (row k) (sq_pos_of_ne_zero hk)⟩
  have pair := Finset.sum_le_sum (s := univ) fun i _ =>
    Finset.sum_le_sum (s := univ) fun j _ => point i j
  have swap (l : Fin n → Fin n → ℝ) : ∑ i, ∑ j, l j i = ∑ i, ∑ j, l i j := sum_comm
  simp only [Finset.sum_ite_eq,mem_univ,if_true,Finset.sum_add_distrib,
    ← Finset.mul_sum,swap g,swap u] at pair
  have pos : 0 < ∑ i, ∑ j, g i j := by linarith
  rw [total_eq,total_eq]
  simp only [g,a,b,Finset.sum_sub_distrib] at pos
  simp only [Finset.mul_sum]
  simp only [mul_assoc] at pos ⊢
  linarith

end Gross.RealNine
