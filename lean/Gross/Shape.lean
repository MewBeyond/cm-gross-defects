import Gross.ExtendBasis

/-! Coordinate labels for the prescribed kernel dimensions.
The third and fourth parts are the free positions in the two lists. -/

noncomputable section
namespace Gross.Bilateral

open Matrix Function
open scoped Classical
set_option autoImplicit false

structure Shape where
  k : ℕ
  t : ℕ
  z : ℕ
  pk : 0 < k
  pt : 0 < t
  kt : k ≤ t+z
  tk : t ≤ k+z

namespace Shape

variable (d : Shape)

abbrev m := d.k+d.z
abbrev n := d.t+d.z
abbrev r := max d.k d.t
abbrev ell := d.n-d.k
abbrev q := d.m*d.k + d.t*d.ell

abbrev Box := (Fin d.m × Fin d.k) ⊕ (Fin d.t × Fin d.ell)
abbrev Cell (A B : Type) := d.Box ⊕ (A ⊕ B)
abbrev Axis (A B : Type) := Fin d.q ⊕ (A ⊕ B)

lemma m_le : d.m ≤ d.q := (Nat.le_mul_of_pos_right _ d.pk).trans (Nat.le_add_right _ _)
lemma n_le : d.n ≤ d.q := by
  have e : d.q + d.t*d.k = d.m*d.k + d.t*d.n := by
    unfold q ell
    rw [add_assoc,← Nat.mul_add,Nat.sub_add_cancel d.kt]
  have h : d.t*d.k ≤ d.m*d.k := Nat.mul_le_mul_right d.k d.tk
  have l := Nat.le_mul_of_pos_left d.n d.pt
  have hl := (Nat.add_le_add l h).trans_eq (Nat.add_comm _ _)
  rw [← e] at hl
  exact Nat.le_of_add_le_add_right hl

lemma card_box : Fintype.card d.Box = d.q := by
  simp [Box,q]

def firstK : Fin d.k := ⟨0,d.pk⟩
def firstT : Fin d.t := ⟨0,d.pt⟩
def firstM : Fin d.m := ⟨0,d.pk.trans_le (Nat.le_add_right _ _)⟩

def tin (i : Fin d.t) : Fin d.m := Fin.castLE d.tk i
def kin (i : Fin d.k) : Fin d.n := Fin.castLE d.kt i
def above (i : Fin d.ell) : Fin d.n := ⟨d.k+i.val,by have hi : i.val < d.n-d.k := i.2; omega⟩

lemma tin_inj : Injective d.tin := fun _ _ e => by have he := congrArg Fin.val e; exact Fin.ext he
lemma kin_inj : Injective d.kin := fun _ _ e => by have he := congrArg Fin.val e; exact Fin.ext he
lemma above_inj : Injective d.above :=
  fun _ _ e => Fin.ext (Nat.add_left_cancel (congrArg Fin.val e))
lemma distinct (i : Fin d.k) (l : Fin d.ell) : d.kin i ≠ d.above l := by
  intro e
  have eq : i.val = d.k + l.val := congrArg Fin.val e
  omega

lemma partition (j : Fin d.n) : (∃ i, j = d.kin i) ∨ ∃ l, j = d.above l := by
  by_cases e : j.val < d.k
  · exact Or.inl ⟨⟨j.val,e⟩,rfl⟩
  · exact Or.inr ⟨⟨j.val-d.k,by unfold ell; omega⟩,Fin.ext (by simp [above];omega)⟩

def label (j : Fin d.n) : d.Box :=
  if e : j.val < d.k then .inl (d.firstM,⟨j.val,e⟩)
  else .inr (d.firstT,⟨j.val-d.k,by unfold ell; omega⟩)

@[simp] lemma label_k (i : Fin d.k) : d.label (d.kin i) = .inl (d.firstM,i) := by
  rw [label,dif_pos (show (d.kin i).val < d.k from i.2)]
  rfl

@[simp] lemma label_l (i : Fin d.ell) : d.label (d.above i) = .inr (d.firstT,i) := by
  simp [label,above]

lemma label_inj : Injective d.label := by
  intro i j h
  rcases d.partition i with ⟨u,rfl⟩|⟨u,rfl⟩ <;>
    rcases d.partition j with ⟨v,rfl⟩|⟨v,rfl⟩ <;> simp_all

def rowLabel (i : Fin d.m) : d.Box := .inl (i,d.firstK)

lemma row_inj : Injective d.rowLabel := by
  intro i j h
  simpa [rowLabel] using h

def cut {a b : ℕ} (h : a ≤ b) : Fin a ↪ Fin b :=
  ⟨Fin.castLE h,fun _ _ e => by have he := congrArg Fin.val e; exact Fin.ext he⟩

variable {A B : Type}

def core (i : Fin d.q) : d.Axis A B := .inl i

def colNum : Fin d.n ↪ d.Axis A B := (cut d.n_le).trans Embedding.inl
def rowNum : Fin d.m ↪ d.Axis A B := (cut d.m_le).trans Embedding.inl

def low (i : Fin d.k) : d.Axis A B := d.colNum (d.kin i)
def start (i : Fin d.t) : d.Axis A B := d.rowNum (d.tin i)

def ktail (z : Fin d.z) : d.Axis A B := d.rowNum ⟨d.k+z.val,Nat.add_lt_add_left z.2 _⟩
def ttail (z : Fin d.z) : d.Axis A B := d.colNum ⟨d.t+z.val,Nat.add_lt_add_left z.2 _⟩

end Shape
end Gross.Bilateral
