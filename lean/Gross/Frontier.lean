import Gross.Budget
import Gross.GridLift

/-! Exact nullity and the lower boundary of the three degrees. The
row order is support, silent rows, remaining rows. -/

noncomputable section
namespace Gross
namespace Grid

open Matrix Module
open scoped Classical
set_option autoImplicit false

variable {I Z A B O K F : Type} [Field K] [Field F] [Algebra F K]
  [Fintype I] [Fintype Z] [Fintype A] [Fintype B]

variable (o : I) (D : Data I Z A B K)

lemma hits : LinearMap.range (basisChange o D).mulVecLin ≤
    solution (transform o D) (slopes o D) := by
  rintro _ ⟨v,rfl⟩
  rw [solution,LinearMap.mem_ker,← shift_eq]
  have he : shift (transform o D) (slopes o D) = transform o D - diagUp (slopes o D) := by
    ext i j
    by_cases h : i = Sum.inl j <;> simp [Matrix.sub_apply,shift,diagUp,h]
  rw [he]
  change (transform o D - diagUp (slopes o D)) *ᵥ (basisChange o D *ᵥ v) = 0
  rw [Matrix.mulVec_mulVec,cancel,Matrix.zero_mulVec]

lemma marked_mem : marked o D ∈ solution (transform o D) (slopes o D) := by
  apply hits
  refine ⟨fun _ => 1,?_⟩
  funext s
  change (∑ i, basisChange o D s i * 1) = _
  simp [marked]

lemma large : Fintype.card I ≤ finrank K (solution (transform o D) (slopes o D)) := by
  have hi : Function.Injective (basisChange o D).mulVecLin := by
    intro u v h
    have he := congrArg (select.mulVecLin : (Col I Z A B → K) →ₗ[K] (I → K)) h
    change (select : Matrix I (Col I Z A B) K) *ᵥ (basisChange o D *ᵥ u) = (select : Matrix I (Col I Z A B) K) *ᵥ (basisChange o D *ᵥ v) at he
    rwa [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,normalized,Matrix.one_mulVec,
      Matrix.one_mulVec] at he
  have h := Submodule.finrank_mono (hits o D)
  rwa [LinearMap.finrank_range_of_inj hi,finrank_pi] at h

lemma slope_fit :
    Fits F (slopes o D)
      (Fintype.card I * (Fintype.card I + Fintype.card Z) + Fintype.card B) := by
  apply fits_free (fun a : A => Sum.inr (Sum.inl a))
  · exact fun _ _ e => Sum.inl.inj (Sum.inr.inj e)
  · exact fun _ => (known F ∅).zero_mem
  · simp only [Fintype.card_sum,Fintype.card_prod]
    rw [mul_comm]
    omega

lemma vector_fit :
    Fits F (marked o D)
      (Fintype.card I * (Fintype.card I + Fintype.card Z - 1) + Fintype.card A) := by
  let p : I ⊕ B → Col I Z A B := Sum.elim pivot fun b => .inr (.inr b)
  apply fits_free p
  · rintro (i|b) (j|c) h
    · exact congrArg Sum.inl (congrArg Prod.snd (Sum.inl.inj h))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj h))
  · rintro (i|b)
    · change marked o D (pivot i) ∈ _
      rw [marked_pivot]
      exact (known F ∅).one_mem
    · change marked o D (.inr (.inr b)) ∈ _
      rw [marked_fixed]
      exact (known F ∅).one_mem
  · have hp : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨o⟩
    have e : Fintype.card I * (Fintype.card I + Fintype.card Z - 1) + Fintype.card I =
        (Fintype.card I + Fintype.card Z) * Fintype.card I := by
      rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega),mul_comm]
    simp only [Col,Fintype.card_sum,Fintype.card_prod]
    omega

variable [Fintype O] [IsAlgClosed K]

def live (M : Matrix (Row I Z A B ⊕ O) (Col I Z A B) K) :
    Data I Z A B K := M.submatrix Sum.inl id

theorem attainable (o : I) (M : Matrix (Row I Z A B ⊕ O) (Col I Z A B) K)
    (h : Generic F M) :
    let k := Fintype.card I
    let z := Fintype.card Z
    let u := k*(k+z) + Fintype.card B
    let w := k*(k+z-1) + Fintype.card A
    ∃ d v : Col I Z A B → K, (∀ i, v i ≠ 0) ∧ v ∈ solution (live M) d ∧
      (∀ e : O, (∑ s, M (.inr e) s * v s) ≠ 0) ∧
      finrank K (solution (live M) d) = k ∧
      ExactCost F d u ∧ ExactCost F v w ∧ ExactCost F (Sum.elim d v) (u+w) := by
  obtain ⟨D,he,hn,ho⟩ := lift o M h
  have hm : Generic F (live M) := AlgebraicIndependent.comp h
    (fun p : Row I Z A B × Col I Z A B => (Sum.inl p.1,p.2))
    (by
      rintro ⟨i,j⟩ ⟨r,s⟩ h'
      simpa only [Prod.mk.injEq,Sum.inl.injEq] using h')
  have hf : live M = transform o D := Matrix.ext fun i j => (he i j).symm
  rw [hf] at hm ⊢
  refine ⟨slopes o D,marked o D,hn,marked_mem o D,ho,?_⟩
  apply equality_case hm (Fintype.card_pos_iff.mpr ⟨o⟩) (marked_mem o D) hn
    (large o D) (slope_fit o D) (vector_fit o D)
  simp only [Col,Fintype.card_sum,Fintype.card_prod]
  ring

end Grid
end Gross
