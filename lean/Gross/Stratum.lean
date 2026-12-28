import Gross.Spectrum
import Gross.DualBounds

/-! A normalized chart with fixed support and fixed vanishing local pairs. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Matrix Finset

variable {I F K : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {R : Matrix I I K} {x y : I → K} {α β γ k t : ℕ}

def same (R : Matrix I I K) (x y : I → K) : Prop :=
  (∀ i, x i ≠ 0 ↔ y i ≠ 0) ∧
  (∀ i, (x i = 0 ∧ R.mulVecLin x i = 0) ↔ (y i = 0 ∧ R.mulVecLin y i = 0))

def measured (F : Type) [Field F] [Algebra F K] (R : Matrix I I K) (y : I → K)
    (k t α β γ : ℕ) (P Q : I → Prop) [Fintype (Subtype P)] [Fintype (Subtype Q)] : Prop :=
  let r : Subtype P ⊕ Subtype Q → I := Sum.elim Subtype.val Subtype.val
  let a : Subtype P → K := fun i => R.mulVecLin y i / y i
  let b : Subtype P → K := fun i => y i
  finrank K (solution (R.submatrix r Subtype.val) a) = k ∧
  finrank K (solution (R.transpose.submatrix r Subtype.val) a) = t ∧
  ExactCost F a α ∧ ExactCost F b β ∧ ExactCost F (Sum.elim a b) γ

lemma reindex {P Q P' Q' : I → Prop}
    [e : Fintype (Subtype P)] [f : Fintype (Subtype Q)]
    [e' : Fintype (Subtype P')] [f' : Fintype (Subtype Q')]
    (he : P = P') (hf : Q = Q') (h : measured F R y k t α β γ P Q) :
    measured F R y k t α β γ P' Q' := by
  subst P'
  subst Q'
  have he' : e = e' := Subsingleton.elim _ _
  have hf' : f = f' := Subsingleton.elim _ _
  subst e'
  subst f'
  exact h

lemma on_stratum {a v : Active x → K} (hs : same R x y)
    (hy : y = Gross.pad x v) (hv : v ∈ solution (block R x) a)
    (hn : ∀ i, v i ≠ 0)
    (hl : finrank K (solution (block R x) a) = k)
    (hr : finrank K (solution (other R x) a) = t)
    (ha : ExactCost F a α) (hb : ExactCost F v β) (hg : ExactCost F (Sum.elim a v) γ) :
    finrank K (solution (block R y) (ratio R y)) = k ∧
    finrank K (solution (other R y) (ratio R y)) = t ∧
    ExactCost F (ratio R y) α ∧ ExactCost F (keep y y) β ∧
      ExactCost F (Sum.elim (ratio R y) (keep y y)) γ := by
  have hv' : (fun i : Active x => y i) = v := by rw [hy]; exact keep_pad x v
  have hz : ∀ i, x i = 0 → y i = 0 :=
    fun i h => Classical.byContradiction fun hn => (hs.1 i).mpr hn h
  have h' : (fun i : Active x => R.mulVecLin y i / y i) = a := by
    funext i
    have hi : R.mulVecLin y i = a i * v i := by
      rw [← row_restrict R x hz i]
      have e (j : Active x) : y j = v j := congrFun hv' j
      simp_rw [e]
      exact solve.mp hv (.inl i)
    change R.mulVecLin y i / y i = a i
    rw [hi,show y i = v i from congrFun hv' i,mul_div_cancel_right₀ _ (hn i)]
  have hm : measured F R y k t α β γ (fun i => x i ≠ 0)
      (fun i => x i = 0 ∧ R.mulVecLin x i = 0) := by
    unfold measured
    dsimp only
    rw [h',hv']
    exact ⟨hl,hr,ha,hb,hg⟩
  exact reindex (P' := fun i => y i ≠ 0) (Q' := fun i => y i = 0 ∧ R.mulVecLin y i = 0)
    (funext fun i => propext (hs.1 i)) (funext fun i => propext (hs.2 i)) hm

end Gross.Spectrum
