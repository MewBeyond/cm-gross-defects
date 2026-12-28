import Gross.Trade
import Gross.Frontier

/-! The one-sided chart also realizes the least possible left
nullity. This includes the case where that nullity is zero. -/

noncomputable section
namespace Gross.Bilateral

open Matrix Module CrossBlock
open scoped Classical
set_option autoImplicit false

variable {I Z A B O K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra F K]
  [Fintype I] [Fintype Z] [Fintype A] [Fintype B] [Fintype O]

lemma least_price (k z : ℕ) : price k (k-z) z = k*(k+z) := by
  by_cases h : z ≤ k
  · simp [price,Nat.sub_add_cancel h]
  · simp [price,Nat.sub_eq_zero_of_le (le_of_not_ge h)]

theorem minimal (o : I)
    (M : Matrix (Grid.Row I Z A B ⊕ O) (Grid.Row I Z A B) K) (h : Generic F M) :
    Attained F M (Fintype.card I) (Fintype.card I - Fintype.card Z)
      (Fintype.card A) (Fintype.card B) := by
  let T := M.submatrix id (Sum.inl : Grid.Col I Z A B → Grid.Row I Z A B)
  have ht : Generic F T := AlgebraicIndependent.comp h
    (fun p : (Grid.Row I Z A B ⊕ O) × Grid.Col I Z A B => (p.1,Sum.inl p.2))
    (by
      rintro ⟨i,j⟩ ⟨r,s⟩ e
      simpa only [Prod.mk.injEq,Sum.inl.injEq] using e)
  obtain ⟨D,he,hn,ho⟩ := Grid.lift o T ht
  have hm : rect (inside M) = Grid.transform o D := Matrix.ext fun i j => (he i j).symm
  let k := Fintype.card I
  let z := Fintype.card Z
  have hk : 0 < k := Fintype.card_pos_iff.mpr ⟨o⟩
  have hm' : Grid.marked o D ∈ solution (rect (inside M)) (Grid.slopes o D) := by
    rw [hm]
    exact Grid.marked_mem _ _
  have hl : k ≤ finrank K (solution (rect (inside M)) (Grid.slopes o D)) := by
    rw [hm]
    exact Grid.large _ _
  have hr : k - z ≤ finrank K (solution (rect (inside M)ᵀ) (Grid.slopes o D)) := by
    have hh := gap (rect (inside M)) (rect (inside M)ᵀ) (Grid.slopes o D) (fun _ _ => rfl)
    exact Nat.sub_le_iff_le_add.mpr (hl.trans hh)
  have hs : Fintype.card (Grid.Col I Z A B) =
      k*(k+z) + (Fintype.card A + Fintype.card B) := by
    simp only [Grid.Col,Fintype.card_sum,Fintype.card_prod]
    rw [mul_comm]
  have he' : k*(k+z)-k = k*(k+z-1) := by rw [Nat.mul_sub,Nat.mul_one]
  have hu : Fits F (Grid.slopes o D) (price k (k-z) z + Fintype.card B) := by
    rw [least_price]
    exact Grid.slope_fit o D
  have hv : Fits F (Grid.marked o D) (price k (k-z) z - k + Fintype.card A) := by
    rw [least_price,he']
    exact Grid.vector_fit o D
  refine ⟨Grid.slopes o D,Grid.marked o D,hn,⟨Grid.pivot o,Grid.marked_pivot o D o⟩,hm',ho,?_⟩
  exact exact_cost _ _ _ (independent_pair h) (fun _ _ => rfl)
    _ hm' hn hk (by change k ≤ k-z+z; omega) (by change k-z ≤ k+z; omega) hl hr hu hv
    (by rw [hs]; dsimp only [k,z]; rw [least_price]; ac_rfl)

end Gross.Bilateral
