import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring

/-!
A right inverse for the linearized rectangular equations.
There are k+z groups of k columns and two sets of extra columns.
For this labelling the pivots use one position in each of the first
k groups. Each pivot has its own coordinate row in the kernel basis.
-/

noncomputable section
namespace Gross
namespace Grid

open Matrix Finset
open scoped Classical
set_option autoImplicit false

abbrev Col (I Z A B : Type) := ((I ⊕ Z) × I) ⊕ (A ⊕ B)
abbrev Row (I Z A B : Type) := Col I Z A B ⊕ Z

variable {I Z A B R : Type} [CommRing R]

def pivot (i : I) : Col I Z A B := .inl (.inl i,i)

variable (o : I)

def label : Col I Z A B → I := Sum.elim Prod.snd (fun _ => o)
def mark : I ⊕ Z → I := Sum.elim id (fun _ => o)

def unitRows : Matrix (Col I Z A B) I R :=
  Matrix.of fun s i => if label o s = i then 1 else 0

def select : Matrix I (Col I Z A B) R :=
  Matrix.of fun i s => if pivot i = s then 1 else 0

@[simp] lemma label_pivot (i : I) : label o (pivot i : Col I Z A B) = i := rfl

@[simp] lemma unitRows_pivot (i j : I) :
    unitRows o (pivot i : Col I Z A B) j = (if i = j then 1 else 0 : R) := rfl

def insertRow (v : Row I Z A B → R) : Col I Z A B → R
  | .inl (j,i) => if i = mark o j then
      Sum.elim (fun _ => 0) (fun z => v (.inr z)) j else v (.inl (.inl (j,i)))
  | .inr e => v (.inl (.inr e))

@[simp] lemma insert_pivot (v : Row I Z A B → R) (i : I) : insertRow o v (pivot i) = 0 := by
  simp [insertRow,pivot,mark]

variable [Fintype I]

/-- In each group subtract the whole group sum at its marked position.
The additional bottom rows retain the unused marked coordinates. -/
def balance (d : Col I Z A B → R) : Row I Z A B → R
  | .inl (.inl (j,i)) =>
    d (.inl (j,i)) - (if i = mark o j then ∑ t : I, d (.inl (j,t)) else 0)
  | .inl (.inr e) => d (.inr e)
  | .inr z => d (.inl (.inr z,o))

lemma balance_zero : balance o (0 : Col I Z A B → R) = 0 := by
  funext r
  rcases r with (⟨j,i⟩|e)|z <;> simp [balance]

lemma balance_insert (v : Row I Z A B → R)
    (hv : ∀ j, ∑ i : I, v (.inl (.inl (j,i))) = 0) :
    balance o (insertRow o v) = v := by
  funext r
  rcases r with (⟨j,i⟩|e)|z
  · let b := mark o j
    let c : R := Sum.elim (fun _ => 0) (fun z => v (.inr z)) j
    have he (t : I) : insertRow o v (.inl (j,t)) = v (.inl (.inl (j,t))) +
        (if t = b then c - v (.inl (.inl (j,b))) else 0) := by
      by_cases h : t = b
      · subst t
        simp [insertRow,c,b]
      · simp [insertRow,show t ≠ mark o j from h,h]
    rw [balance,he]
    simp_rw [he,sum_add_distrib,hv]
    by_cases h : i = b
    · subst i
      simp [b]
    · simp [h,show i ≠ mark o j from h]
  · rfl
  · simp [balance,insertRow,mark]

def difference (s c : Col I Z A B) : R :=
  (if s = c then 1 else 0) - (if pivot (label o s) = c then 1 else 0)

def base : Matrix (Row I Z A B) (Col I Z A B) R :=
  Matrix.of fun r c => balance o (fun s => difference o s c) r

lemma map_base {L : Type} [CommRing L] (f : R →+* L) (r : Row I Z A B)
    (c : Col I Z A B) :
    f (base o r c) = base o r c := by
  rcases r with (⟨j,i⟩|e)|z <;>
    simp [base,balance,difference,apply_ite f]

variable [Fintype Z] [Fintype A] [Fintype B]

lemma left_select (Y : Matrix (Col I Z A B) I R) (i t : I) :
    ((select : Matrix I (Col I Z A B) R) * Y) i t = Y (pivot i) t := by
  simp [select,Matrix.mul_apply,ite_mul]

lemma base_apply (x : Col I Z A B → R) (r : Row I Z A B) :
    (∑ c, base o r c * x c) = balance o (fun s => x s - x (pivot (label o s))) r := by
  have he (s : Col I Z A B) :
      (∑ c, difference o s c * x c) = x s - x (pivot (label o s)) := by
    simp [difference,sub_mul,sum_sub_distrib,ite_mul]
  rcases r with (⟨j,i⟩|e)|z
  · simp only [base,of_apply,balance,sub_mul,sum_sub_distrib,he]
    by_cases h : i = mark o j
    · simp only [h,↓reduceIte,sum_mul]
      rw [sum_comm]
      simp_rw [he,sum_sub_distrib]
    · simp [h]
  · exact he _
  · exact he _

theorem base_unit :
    (base o * unitRows o : Matrix (Row I Z A B) I R) = 0 := by
  ext r i
  rw [Matrix.mul_apply,base_apply]
  have he : (fun s : Col I Z A B => (unitRows o s i : R) -
      unitRows o (pivot (label o s) : Col I Z A B) i) = 0 := by
    funext s
    simp [unitRows]
  rw [he,balance_zero]
  rfl

theorem base_insert (v : Row I Z A B → R)
    (hv : ∀ j, ∑ i : I, v (.inl (.inl (j,i))) = 0) (r : Row I Z A B) :
    (∑ c, base o r c * insertRow o v c) = v r := by
  rw [base_apply]
  simp only [insert_pivot,sub_zero]
  exact congrFun (balance_insert o v hv) r

end Grid
end Gross
