import Gross.Embeddings

/-! From the fifteen evaluations to identities in the field itself.
The factors on both sides of each divisibility are integral. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue Polynomial
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1800000

def polynomial (a : List ℤ) : ℤ[X] :=
  a.foldr (fun c y => C c + X*y) 0

lemma deg_bound (a : List ℤ) :
    (polynomial a).natDegree ≤ a.length - 1 := by
  induction a with
  | nil => simp [polynomial]
  | cons c a ih =>
    change (C c + X * polynomial a).natDegree ≤ (c::a).length - 1
    cases a with
    | nil => simp [polynomial]
    | cons e b =>
      refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_mul_le).trans ?_))
      · simp
      · rw [natDegree_X]
        simp only [List.length_cons] at *
        omega

lemma eval_list (t : ℤ) (a : List ℤ) : (polynomial a).eval t = poly a t := by
  induction a with
  | nil => simp [poly,polynomial]
  | cons c a ih =>
    change eval t (C c + X * polynomial a) = c + t * poly a t
    rw [eval_add,eval_C,eval_mul,eval_X,ih]

lemma eval_g (t : ℤ) : g.eval t = defining t := by
  simp [g,defining,f,poly]
  ring

lemma product_polynomial (p : ℤ) (a : Generator) (h : productTest p a = true) :
    polynomial a.g * polynomial a.factor = C (p^a.h) + g * polynomial a.quotient := by
  simp only [productTest,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨hg,ha⟩,hq⟩,he⟩ := h
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
    (f := fun i : Fin 15 => (i.val:ℤ))
  · intro i j e
    exact Fin.ext (Int.ofNat_inj.mp e)
  · intro i
    rw [eval_sub,eval_mul,eval_add,eval_C,eval_mul,eval_g,eval_list,eval_list,eval_list]
    exact sub_eq_zero.mpr (he i.val (List.mem_range.mpr i.isLt))
  · rw [Fintype.card_fin]
    apply Nat.lt_succ_of_le
    apply (natDegree_sub_le _ _).trans
    have hm (b : List ℤ) (e : b.length = 8) : (polynomial b).natDegree ≤ 7 :=
      (deg_bound b).trans (by rw [e])
    refine max_le (natDegree_mul_le.trans (Nat.add_le_add (hm _ hg) (hm _ ha))) ?_
    refine (natDegree_add_le _ _).trans (max_le (by simp) (natDegree_mul_le.trans ?_))
    rw [degree]
    exact Nat.add_le_add (le_refl 8) ((deg_bound a.quotient).trans (by rw [hq]))

lemma integral_root : IsIntegral ℤ α := by
  refine ⟨g,monic,?_⟩
  change aeval α g = 0
  simpa [g,Residue.octic,map_ofNat] using equation

def element (a : List ℤ) : FieldK := aeval α (polynomial a)

lemma element_cons (c : ℤ) (a : List ℤ) : element (c::a) = c + α * element a := by
  change aeval α (C c + X * polynomial a) = _
  simp [element]

lemma is_integer (a : List ℤ) : IsIntegral ℤ (element a) := by
  induction a with
  | nil => simp [element,polynomial,isIntegral_zero]
  | cons c a ih =>
    rw [element_cons]
    exact IsIntegral.add (show IsIntegral ℤ (c:FieldK) from isIntegral_algebraMap)
      (integral_root.mul ih)

lemma factorization (p : ℤ) (a : Generator) (h : productTest p a = true) :
    element a.g * element a.factor = (p:FieldK)^a.h := by
  have hg : aeval α g = 0 := by simpa [g,Residue.octic,map_ofNat] using equation
  unfold element
  rw [← map_mul,product_polynomial p a h,map_add,map_mul,hg]
  simp

def Divisors (p : ℕ) (d : Table) : Prop :=
  ∀ i, let a := gen d i
       0 < a.h ∧ productTest p a = true

theorem divisors509 : Divisors 509 at509 := by unfold Divisors; decide +kernel
theorem divisors1619 : Divisors 1619 at1619 := by unfold Divisors; decide +kernel

theorem global_product {p : ℕ} {d : Table} (hv : Divisors p d) (i : Four) :
    let a := gen d i
    0 < a.h ∧ IsIntegral ℤ (element a.g) ∧ IsIntegral ℤ (element a.factor) ∧
    element a.g * element a.factor = (p:FieldK)^a.h := by
  refine ⟨(hv i).1,is_integer _,is_integer _,?_⟩
  simpa using factorization _ _ (hv i).2

end Gross.OcticField
