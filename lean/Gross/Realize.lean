import Gross.SharedDiagonal
import Gross.PlanLift

/-! The normalized basis has its k pivot coordinates and all marked
extra coordinates fixed. The independent specialization therefore
attains the full boundary at the two prescribed nullities. -/

noncomputable section
namespace Gross.Bilateral.Shape

open Matrix Module
open scoped Classical
set_option autoImplicit false

variable (d : Shape) {A B F : Type} [Field F] [Fintype A] [Fintype B]

def residual (D : d.Domain A B F) :=
  D - diagonal (Fin d.z) (d.chooseD (d.coords D))

lemma residual_eq (D : d.Domain A B F) :
    d.coords (d.residual D) = d.coords D - d.action (d.chooseD (d.coords D)) :=
  d.difference _ _

def both (D : d.Domain A B F) :
    Step (d.vertical.base d.horizontal) (d.coords (d.residual D)) :=
  d.vertical.correction d.horizontal _
    (by rw [residual_eq]; exact d.column_compatibility _)
    (by rw [residual_eq]; exact d.row_compatibility _)

def restored (D : d.Domain A B F) : Step d.model (d.residual D) :=
  (d.vertical.base d.horizontal).liftStep d.src d.dst _ (d.both D)

lemma originalRow (D : d.Domain A B F) (s : d.Cell A B) (i : Fin d.k) :
    (d.restored D).H (.inl s) i =
    ∑ j : d.Axis A B, d.xFrame.X s j *
      d.vertical.basisStep (d.coords (d.residual D)) (.inl j) i :=
  push_top d.xFrame.X (d.both D).H s i

lemma pivot_zero (D : d.Domain A B F) (j i : Fin d.k) :
    (d.restored D).H (.inl (d.pivot j)) i = 0 := by
  rw [originalRow]
  simp only [src_at_pivot,ite_mul,one_mul,zero_mul,Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change -d.vertical.fill (d.vertical.force (d.coords (d.residual D)) i) (.inl (d.vertical.low j)) = (0:F)
  rw [Window.fill_low,neg_zero]

set_option maxHeartbeats 600000 in
lemma extra_shift (D : d.Domain A B F) (b : B) (i : Fin d.k) :
    (d.restored D).H (.inl (.inr (.inr b))) i =
      -d.coords (d.residual D) (.inl (.inr (.inr b))) (d.vertical.index i) := by
  rw [originalRow]
  simp only [src_extra,add_mul,ite_mul,one_mul,zero_mul,Finset.sum_add_distrib,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true]
  change -d.vertical.fill (d.vertical.force (d.coords (d.residual D)) i) (.inl (.inr (.inr b))) +
    -d.vertical.fill (d.vertical.force (d.coords (d.residual D)) i) (.inl (d.vertical.low d.firstK)) = _
  have hn : ¬ d.q < d.k + d.z := not_lt.mpr d.m_le
  have hk : ¬ d.q < d.k := by omega
  rw [Window.fill_low,neg_zero,add_zero,Window.fill]
  simp only [Window.number,Sum.elim_inr,show d.vertical.a = d.k from rfl,dif_neg hk,dif_neg hn]
  rfl

def tangent (D : d.Domain A B F) : Tangent (d.layout (A := A) (B := B)) D where
  d := d.chooseD (d.coords D)
  w := d.restored D
  hr z i := by
    exact (push_bot d.xFrame.X (d.both D).H z i).trans (neg_zero (G := F))
  hl z i := by
    exact (pull_bot d.yFrame.Xᵀ (d.both D).J i z).trans (neg_zero (G := F))
  sd _ := rfl
  sv i := by
    cases i with
    | inl j =>
      change mark (d.restored D).H (d.pivot j) = 0
      simp [mark,pivot_zero]
    | inr b =>
      change mark (d.restored D).H (.inr (.inr b)) = 0
      simp only [mark,extra_shift,Finset.sum_neg_distrib]
      change -d.endTarget (d.coords (d.residual D)) b = 0
      rw [residual_eq,end_compatibility,neg_zero]

variable {O K : Type} [Fintype O] [Field K] [IsAlgClosed K] [Algebra F K]

theorem attained (M : Matrix (d.All A B ⊕ O) (d.All A B) K) (h : Generic F M) :
    Attained F M d.k d.t (Fintype.card A) (Fintype.card B) := by
  let l : Plan (d.Cell A B) (Fin d.z) O (Fin d.k) (Fin d.t) A B F :=
    d.layout.plan d.tangent O
  have ha : Fintype.card (Fin d.k) ≤ Fintype.card (Fin d.t) + Fintype.card (Fin d.z) := by
    simpa using d.kt
  have hb : Fintype.card (Fin d.t) ≤ Fintype.card (Fin d.k) + Fintype.card (Fin d.z) := by
    simpa using d.tk
  have hs : Fintype.card (d.Cell A B) =
      CrossBlock.price (Fintype.card (Fin d.k)) (Fintype.card (Fin d.t))
        (Fintype.card (Fin d.z)) + Fintype.card A + Fintype.card B := by
    unfold Cell
    rw [Fintype.card_sum,d.card_box]
    simp [q,m,ell,n,CrossBlock.price,add_assoc,mul_comm]
  simpa using l.attain d.firstK ha hb hs M h

end Gross.Bilateral.Shape
