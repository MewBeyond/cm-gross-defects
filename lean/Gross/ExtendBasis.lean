import Mathlib.LinearAlgebra.Matrix.SemiringInverse
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Ring

/-! A list of coordinates with a specified dual can be
completed by unit vectors at the unused positions. -/

noncomputable section
namespace Gross.Bilateral

open Function Matrix
open scoped Classical
set_option autoImplicit false

variable {H P S R : Type}

theorem align [Fintype H] [Fintype S] (p : P ≃ S) (g : H ↪ P) (f : H ↪ S) :
    ∃ e : P ≃ S, ∀ i, e (g i) = f i := by
  let q := g.trans p.toEmbedding
  let a := q.toEquivRange.symm.trans f.toEquivRange
  refine ⟨p.trans a.extendSubtype,fun i => ?_⟩
  change a.extendSubtype (q i) = f i
  rw [a.extendSubtype_apply_of_mem _ (Set.mem_range_self i)]
  change f (q.toEquivRange.symm (q.toEquivRange i)) = f i
  rw [Equiv.symm_apply_apply]

variable [Fintype H] [Fintype P] [Fintype S] [CommRing R]

structure Completion (P S R : Type) [Fintype P] [Fintype S] [CommRing R] where
  X : Matrix S P R
  Y : Matrix P S R
  xy : X * Y = 1
  yx : Y * X = 1

namespace Completion

variable (g : H ↪ P) (e : P ≃ S) (U : Matrix S H R) (L : Matrix H S R)

def columns : Matrix S P R :=
  Matrix.of fun i j => if h : j ∈ Set.range g then U i h.choose else if i = e j then 1 else 0

def rows : Matrix P S R :=
  Matrix.of fun i j => if h : i ∈ Set.range g then L h.choose j else
    (if e i = j then 1 else 0) - (U*L) (e i) j

omit [Fintype P] [Fintype S] in
lemma col (i : S) (j : H) : columns g e U i (g j) = U i j := by
  have h := Set.mem_range_self (f := ⇑g) j
  simp only [columns,of_apply,dif_pos h,g.injective h.choose_spec]

omit [Fintype P] [Fintype S] in
lemma row (i : H) (j : S) : rows g e U L (g i) j = L i j := by
  have h := Set.mem_range_self (f := ⇑g) i
  simp only [rows,of_apply,dif_pos h,g.injective h.choose_spec]

omit [Fintype P] in
theorem complete (h : L * U = 1) (hs : ∀ j ∉ Set.range g, ∀ i, L i (e j) = 0) :
    rows g e U L * columns g e U = 1 := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi : i ∈ Set.range g
  · obtain ⟨u,rfl⟩ := hi
    simp_rw [row]
    by_cases hj : j ∈ Set.range g
    · obtain ⟨v,rfl⟩ := hj
      simp_rw [col]
      rw [← Matrix.mul_apply,h,Matrix.one_apply,Matrix.one_apply]
      simp
    · have hn : g u ≠ j := fun e => hj ⟨u,e⟩
      simp only [columns,of_apply,dif_neg hj]
      simp [mul_ite,hs j hj,hn]
  · by_cases hj : j ∈ Set.range g
    · obtain ⟨v,rfl⟩ := hj
      have hn : i ≠ g v := fun e => hi ⟨v,e.symm⟩
      simp only [col,rows,of_apply,dif_neg hi,sub_mul,Finset.sum_sub_distrib,Matrix.one_apply,
        if_neg hn]
      rw [← Matrix.mul_apply (M := U*L),Matrix.mul_assoc,h,Matrix.mul_one]
      simp [ite_mul]
    · have hz : (U*L) (e i) (e j) = 0 := by simp [Matrix.mul_apply,hs j hj]
      simp only [columns,of_apply,dif_neg hj,mul_ite,mul_one,mul_zero,
        Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      simp only [rows,of_apply,dif_neg hi]
      simp [hz,Matrix.one_apply]

def finish (h : L * U = 1) (hs : ∀ j ∉ Set.range g, ∀ i, L i (e j) = 0) :
    Completion P S R :=
  ⟨columns g e U,rows g e U L,(Matrix.mul_eq_one_comm_of_equiv e).mp (complete g e U L h hs),
    complete g e U L h hs⟩

end Completion
end Gross.Bilateral
