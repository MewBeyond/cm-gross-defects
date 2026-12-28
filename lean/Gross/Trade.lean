import Gross.Prescription

/-! The polynomial plan gives a full-support marked vector, both
exact nullities and the three degrees at the same point. -/

noncomputable section
namespace Gross.Bilateral

open Matrix Module CrossBlock
open scoped Classical
set_option autoImplicit false

variable {S Z O I T A B K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra F K]
    [Fintype S] [Fintype Z] [Fintype O] [Fintype I] [Fintype T] [Fintype A] [Fintype B]

def Attained (F : Type) [Field F] [Algebra F K] (M : Matrix ((S ⊕ Z) ⊕ O) (S ⊕ Z) K)
    (k t a b : ℕ) : Prop :=
  let q := price k t (Fintype.card Z)
  let u := q+b
  let v := q-k+a
  ∃ d x : S → K, (∀ i, x i ≠ 0) ∧ (∃ j, x j = 1) ∧
    x ∈ solution (rect (inside M)) d ∧
    (∀ e : O, (∑ s, M (.inr e) (.inl s) * x s) ≠ 0) ∧
    finrank K (solution (rect (inside M)) d) = k ∧
    finrank K (solution (rect (inside M)ᵀ) d) = t ∧
    ExactCost F d u ∧ ExactCost F x v ∧ ExactCost F (Sum.elim d x) (u+v)

theorem Plan.attain (l : Plan S Z O I T A B F) (i : I)
    (ha : Fintype.card I ≤ Fintype.card T + Fintype.card Z)
    (hb : Fintype.card T ≤ Fintype.card I + Fintype.card Z)
    (hs : Fintype.card S = price (Fintype.card I) (Fintype.card T) (Fintype.card Z) +
      Fintype.card A + Fintype.card B)
    (M : Matrix ((S ⊕ Z) ⊕ O) (S ⊕ Z) K) (hm : Generic F M) :
    Attained F M (Fintype.card I) (Fintype.card T) (Fintype.card A) (Fintype.card B) := by
  let q := price (Fintype.card I) (Fintype.card T) (Fintype.card Z)
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  have hq : Fintype.card I ≤ q := price_ge hi
  change Fintype.card S = q + _ + _ at hs
  obtain ⟨g,hg,he⟩ := Change.specialize _ _ l.independent hm
  obtain ⟨hk,ht,hv⟩ := l.realized g (inside M) (fun i j => he (.inl i,j))
  let d := g ∘ l.d
  let x := g ∘ mark l.w.right
  have hn (s : S) : x s ≠ 0 :=
    fun h => l.marked_ne s (hg (h.trans (map_zero g).symm))
  refine ⟨d,x,hn,⟨l.fixedV (.inl i),by simp [x,l.sv]⟩,hv,?_,?_⟩
  · intro e h
    apply l.extra i e
    apply hg
    rw [map_sum,map_zero,← h]
    exact Finset.sum_congr rfl fun j _ => by
      rw [map_mul]
      exact congrArg (· * x j) (he (.inr e,.inl j))
  · have hd : Fits F d (q+Fintype.card B) :=
      fits_free l.fixedD l.fixedD.injective
        (fun j => by simp [d,l.sd]) (by omega)
    have hx : Fits F x (q-Fintype.card I+Fintype.card A) :=
      fits_free l.fixedV l.fixedV.injective
        (fun j => by simp [x,l.sv]) (by rw [Fintype.card_sum]; omega)
    exact exact_cost _ _ _ (independent_pair hm) (fun _ _ => rfl)
      _ hv hn hi ha hb hk ht hd hx (by omega)

end Gross.Bilateral
