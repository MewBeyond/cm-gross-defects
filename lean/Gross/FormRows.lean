import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A row representation of integral quadratic forms. The first factor
of a term is sparse and the second is dense. We allow zero padding. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false

abbrev Atom (n : ℕ) := Fin n × ℤ
abbrev Term (n : ℕ) := List (Atom n) × List ℤ

variable {n : ℕ}

def plus (c : ℤ) (v : List ℤ) : List ℤ → List ℤ :=
  List.rec (motive := fun _ => List ℤ → List ℤ) id
    (fun b _ f w => match w with
      | [] => (c*b)::f []
      | a::w => (c*b+a)::f w) v

def single (k : ℕ) (c : ℤ) : List ℤ :=
  Nat.rec (motive := fun _ => List ℤ) [c] (fun _ t => 0::t) k

def entry (v : List ℤ) (i : Fin n) := v.getD i.val 0

def eval (v : List ℤ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (entry v i : ℝ)*x i

def atom (a : Atom n) (x : Fin n → ℝ) : ℝ := (a.2 : ℝ)*x a.1

def value (l : List (Atom n)) (x : Fin n → ℝ) : ℝ :=
  (l.map (fun a => atom a x)).sum

def coeff (l : List (Atom n)) (i : Fin n) : ℤ :=
  (l.map (fun a => if a.1 = i then a.2 else 0)).sum

def dense (c : ℤ) (l : List (Atom n)) : List ℤ :=
  List.rec (motive := fun _ => List ℤ) []
    (fun a _ t => plus c (single a.1.val a.2) t) l

def rows (i : Fin n) (s : List (Term n)) : List ℤ :=
  List.rec (motive := fun _ => List ℤ) []
    (fun a _ t => if coeff a.1 i = 0 then t else plus (coeff a.1 i) a.2 t) s

def form (t : List (Term n)) (x : Fin n → ℝ) : ℝ :=
  ∑ i, x i * eval (rows i t) x

def term (u : Term n) (x : Fin n → ℝ) : ℝ := value u.1 x * eval u.2 x

lemma get_plus (c : ℤ) (v w : List ℤ) (i : ℕ) :
    (plus c v w).getD i 0 = c * v.getD i 0 + w.getD i 0 := by
  induction v generalizing w i with
  | nil => simp [plus,List.getD]
  | cons h t ih =>
    cases w with
    | nil =>
      cases i with
      | zero => simp [plus,List.getD]
      | succ i => simpa [List.getD,plus] using ih [] i
    | cons a w =>
      cases i with
      | zero => rfl
      | succ i => exact ih w i

lemma get_single (a : ℤ) (j i : ℕ) :
    (single j a).getD i 0 = if j = i then a else 0 := by
  induction j generalizing i with
  | zero => cases i <;> simp [single,List.getD]
  | succ j ih =>
    cases i with
    | zero => simp [single,List.getD]
    | succ i => simpa [single,List.getD] using ih i

@[simp] lemma eval_nil (x : Fin n → ℝ) : eval [] x = 0 := by
  simp [eval,entry,List.getD]

lemma eval_plus (c : ℤ) (v w : List ℤ) (x : Fin n → ℝ) :
    eval (plus c v w) x = (c : ℝ)*eval v x+eval w x := by
  simp only [eval,entry,get_plus,Int.cast_add,Int.cast_mul,add_mul,mul_assoc,
    Finset.sum_add_distrib,Finset.mul_sum]

lemma eval_single (a : ℤ) (i : Fin n) (x : Fin n → ℝ) :
    eval (single i.val a) x = (a : ℝ)*x i := by
  simp only [eval,entry,get_single,← Fin.ext_iff]
  simp [ite_mul]

lemma eval_dense (c : ℤ) (l : List (Atom n)) (x : Fin n → ℝ) :
    eval (dense c l) x = (c : ℝ)*value l x := by
  induction l with
  | nil => simp [dense,value]
  | cons a l ih =>
    obtain ⟨i,b⟩ := a
    change eval (plus c (single i.val b) (dense c l)) x = _
    rw [eval_plus,eval_single,ih]
    simp [value,atom,mul_add]

lemma by_coeff (l : List (Atom n)) (x : Fin n → ℝ) :
    ∑ i, (coeff l i : ℝ)*x i = value l x := by
  induction l with
  | nil => simp [value,coeff]
  | cons a l ih =>
    simp only [coeff,List.map_cons,List.sum_cons,Int.cast_add,add_mul,
      Finset.sum_add_distrib] at *
    simp only [value,List.map_cons,List.sum_cons] at *
    rw [ih]
    simp [atom,ite_mul]

lemma row_cons (i : Fin n) (u : Term n) (t : List (Term n)) (x : Fin n → ℝ) :
    eval (rows i (u::t)) x =
      (coeff u.1 i : ℝ) * eval u.2 x + eval (rows i t) x := by
  rcases u with ⟨a,b⟩
  change eval (if coeff a i = 0 then rows i t else plus (coeff a i) b (rows i t)) x = _
  by_cases h : coeff a i = 0 <;> simp [h,eval_plus]

lemma form_sum (t : List (Term n)) (x : Fin n → ℝ) :
    form t x = (t.map (fun u => term u x)).sum := by
  induction t with
  | nil => simp [form,rows]
  | cons u t ih =>
    simp only [form,row_cons,mul_add,Finset.sum_add_distrib] at *
    rw [ih,List.map_cons,List.sum_cons,term,← by_coeff,Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

lemma form_append (s t : List (Term n)) (x : Fin n → ℝ) :
    form (s++t) x = form s x + form t x := by
  simp only [form_sum,List.map_append,List.sum_append]

end Gross.RealNine
