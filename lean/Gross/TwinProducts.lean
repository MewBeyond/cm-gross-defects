import Gross.TwinEmbedding
import Gross.Products

/-! For an integral generator exhibit an integral cofactor giving a
power of 101. Check equality modulo the quartic by interpolation. -/

noncomputable section
namespace Gross.Twin

open Polynomial OcticData
open OcticField (polynomial deg_bound eval_list)
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def products (s : Bool) (q : Divisor) : Prop :=
  q.a.length = 4 ∧ q.b.length = 4 ∧ q.k.length = 4 ∧ q.q.length = 9 ∧
  ∀ i : Fin 13, let n := (i.val:ℤ)
                (poly q.a n ^ 2 + poly (radList s) n * poly q.b n ^ 2)*poly q.k n =
                  101^q.h + poly fList n * poly q.q n

theorem gen_products : ∀ s i, products s (pi s i) ∧
    (pi s i).h * (24 / (pi s i).h) = 24 ∧ 0 < (pi s i).h := by
  unfold products
  decide +kernel

theorem unit_products : ∀ s i, products s (unit i) ∧ (unit i).h = 0 ∧
    (unit i).b = [0,0,0,0] := by
  unfold products
  decide +kernel

lemma coeffs (s : Bool) (q : Divisor) (h : products s q) :
    (polynomial q.a^2 + polynomial (radList s)*polynomial q.b^2)*polynomial q.k =
      C (101^q.h) + polynomial fList * polynomial q.q := by
  obtain ⟨ha,hb,hk,hq,he⟩ := h
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin 13 => (i.val:ℤ))
  · intro i j e
    exact Fin.ext (Int.ofNat_inj.mp e)
  · intro i
    simp only [eval_sub,eval_mul,eval_add,eval_pow,eval_C,eval_list]
    exact sub_eq_zero.mpr (he i)
  · rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    have ht (a : List ℤ) (e : a.length = 4) : (polynomial a).natDegree ≤ 3 :=
      (deg_bound a).trans (by rw [e])
    have h2 (a : List ℤ) (e : a.length = 4) : (polynomial a ^ 2).natDegree ≤ 6 := by
      rw [natDegree_pow]
      exact Nat.mul_le_mul_left _ (ht a e)
    have hr := ht (radList s) (by cases s <;> rfl)
    have hf : (polynomial fList).natDegree ≤ 4 := (deg_bound _).trans (by decide)
    have hv : (polynomial q.q).natDegree ≤ 8 := (deg_bound _).trans (by rw [hq])
    apply (natDegree_sub_le _ _).trans
    apply max_le
    · apply natDegree_mul_le.trans
      refine Nat.add_le_add (b := 9) ((natDegree_add_le _ _).trans (max_le ?_ ?_)) (ht _ hk)
      · exact (h2 _ ha).trans (by decide)
      · exact natDegree_mul_le.trans (Nat.add_le_add hr (h2 _ hb))
    · exact (natDegree_add_le _ _).trans
        (max_le (by simp) (natDegree_mul_le.trans (Nat.add_le_add hf hv)))

variable (s : Bool)

def element (a : List ℤ) : K s := aeval (theta s) (polynomial a)
def produce (q : Divisor) : K s := element s q.a + gen s * element s q.b

lemma cons (c : ℤ) (a : List ℤ) : element s (c::a) = c + theta s * element s a := by
  change aeval (theta s) (C c + X * polynomial a) = _
  simp [element]

lemma is_integer (a : List ℤ) : IsIntegral ℤ (element s a) := by
  induction a with
  | nil => simp [element,polynomial,isIntegral_zero]
  | cons c a ih =>
    rw [cons]
    exact IsIntegral.add (show IsIntegral ℤ (c:K s) from isIntegral_algebraMap)
      ((theta_integral s).mul ih)

lemma f_zero : element s fList = 0 := by
  have he := theta_zero s
  unfold quart at he
  simp [fList,cons,show element s [] = 0 by simp [element,polynomial]]
  linear_combination he

lemma rad_eval : element s (radList s) = rad s (theta s) := by
  have h (a : Bool) : element a [] = 0 := by simp [element,polynomial]
  cases s <;> simp [radList,cons,rad,h]
  ring

lemma factor (q : Divisor) (h : products s q) :
    produce s q * ((element s q.a - gen s * element s q.b) * element s q.k) = 101^q.h := by
  have he := congrArg (aeval (theta s)) (coeffs s q h)
  simp only [map_add,map_mul,map_pow,map_ofNat] at he
  change (element s q.a^2 + element s (radList s)*element s q.b^2)*element s q.k =
    101^q.h + element s fList * element s q.q at he
  rw [f_zero,zero_mul,add_zero,rad_eval] at he
  rw [produce,← mul_assoc,← sq_sub_sq,mul_pow,gen_square,neg_mul,sub_neg_eq_add,he]

def Supported (x : K s) : Prop :=
  IsIntegral ℤ x ∧ ∃ (n : ℕ) (y : K s), IsIntegral ℤ y ∧ x*y = 101^n

theorem supported (q : Divisor) (h : products s q) : Supported s (produce s q) := by
  have a := is_integer s q.a
  have b := (gen_integral s).mul (is_integer s q.b)
  exact ⟨a.add b,q.h,_,(a.sub b).mul (is_integer s q.k),factor s q h⟩

lemma supported_bar {x : K s} (h : Supported s x) : Supported s (bar s x) := by
  obtain ⟨hx,n,u,hu,he⟩ := h
  exact ⟨hx.map (bar s),n,bar s u,hu.map (bar s),by rw [← map_mul,he,map_pow,map_ofNat]⟩

end Gross.Twin
