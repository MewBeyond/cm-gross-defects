import Gross.Cubic
import Mathlib.Data.Matrix.Block

/-! A diagonal block and two strips of z coordinate vectors.
The same computation is used before and after transposition. -/

noncomputable section
namespace Gross.Bilateral

open Matrix
open scoped Classical
set_option autoImplicit false

structure Window (q z r : ℕ) where
  a : ℕ
  fits : a+z ≤ q
  small : a ≤ r
  large : r ≤ a+z

namespace Window

variable {q z r : ℕ} {E F I J : Type} [Field F]

abbrev Pos (q : ℕ) (E : Type) := Fin q ⊕ E
abbrev Full (q z : ℕ) (E : Type) := Pos q E ⊕ Fin z

def number : Pos q E → ℕ := Sum.elim Fin.val (fun _ => q)
def active (r : ℕ) (p : Pos q E) : F := if number p < r then 0 else 1

variable (l h : Window q z r)

def atIndex (i : Fin (l.a+z)) : Pos q E := .inl (Fin.castLE l.fits i)
def low (i : Fin l.a) : Pos q E := l.atIndex ⟨i.val,by omega⟩
def tail (j : Fin z) : Pos q E := l.atIndex ⟨l.a+j.val,by omega⟩

@[simp] lemma num (i : Fin (l.a+z)) :
    number (l.atIndex i : Pos q E) = i.val := rfl
@[simp] lemma num_low (i : Fin l.a) :
    number (l.low i : Pos q E) = i.val := rfl
@[simp] lemma num_tail (i : Fin z) :
    number (l.tail i : Pos q E) = l.a+i.val := rfl

lemma inject_low : Function.Injective (l.low : Fin l.a → Pos q E) :=
  fun _ _ e => Fin.ext (congrArg number e)

lemma separate (i : Fin l.a) (j : Fin z) :
    (l.low i : Pos q E) ≠ l.tail j := by
  intro e
  have he : i.val = l.a+j.val := congrArg number e
  omega

lemma inactive (i : Fin l.a) : active r (l.low i : Pos q E) = (0:F) :=
  if_pos (i.2.trans_le l.small)

def kernelForm (v : Full q z E → F) : Fin (l.a+z) → F := fun i =>
  v (.inl (l.atIndex i)) -
    if hr : i.val < r then 0 else v (.inr ⟨i.val-l.a,by have := l.small; omega⟩)

def fill (v : Full q z E → F) : Full q z E → F
  | .inr _ => 0
  | .inl i =>
    if ho : number i < l.a then 0 else
    if hi : number i < l.a+z then v (.inr ⟨number i-l.a,by omega⟩)
    else v (.inl i)

@[simp] lemma fill_low (v : Full q z E → F) (i : Fin l.a) :
    l.fill v (.inl (l.low i)) = 0 := by simp [fill,i.2]

lemma fill_tail (v : Full q z E → F) (j : Fin z) :
    l.fill v (.inl (l.tail j)) = v (.inr j) := by
  simp [fill,j.2]

lemma filled (v : Full q z E → F) (hv : ∀ i, l.kernelForm v i = 0)
    (p : Pos q E) : active r p * l.fill v (.inl p) = v (.inl p) := by
  by_cases hx : number p < l.a+z
  · let i : Fin (l.a+z) := ⟨number p,hx⟩
    have he : p = l.atIndex i := by
      cases p with
      | inl x => rfl
      | inr e => exact (not_lt_of_ge l.fits hx).elim
    have hh := sub_eq_zero.mp (hv i)
    rw [he,hh,active,num]
    by_cases hy : i.val < r
    · simp [hy]
    · have hm : ¬ i.val < l.a := by have := l.small; omega
      simp [hy,fill,hm,i.2]
  · have hy : ¬ number p < r := fun e => hx (e.trans_le l.large)
    have hz : ¬ number p < l.a := by omega
    simp [fill,active,hx,hy,hz]

def pick (f : I → J) : Matrix J I F :=
  Matrix.of fun i j => if f j = i then 1 else 0

variable [Fintype E]

def canonical : Matrix (Full q z E) (Full q z E) F :=
  Matrix.fromBlocks (Matrix.diagonal (active r)) (pick h.tail) (pick l.tail)ᵀ 0

omit [Fintype E] in
lemma trans : (l.canonical h : Matrix (Full q z E) (Full q z E) F)ᵀ = h.canonical l := by
  simp [canonical,Matrix.fromBlocks_transpose]

lemma applied (v : Full q z E → F) (hv : ∀ i, l.kernelForm v i = 0) :
    l.canonical h *ᵥ l.fill v = v := by
  funext i
  rw [Matrix.mulVec,dotProduct,Fintype.sum_sum_type]
  cases i with
  | inl p =>
    simp [canonical,Matrix.diagonal_apply,ite_mul,show ∀ j, l.fill v (.inr j) = 0 from
      fun _ => rfl,l.filled v hv]
  | inr j => simp [canonical,pick,ite_mul,l.fill_tail]

end Window
end Gross.Bilateral
