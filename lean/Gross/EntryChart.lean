import Gross.EntryWindow
import Gross.EntrySlots
import Gross.Neighborhood

/-! The selected minors certify the ranks. Applying the degree table
to the chart certifies both marginal degrees. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter
open scoped Topology

open Entries CrossBlock

theorem Entries.lower_rank {K A B J : Type} [Field K] [Fintype A] [Fintype B]
    [Fintype J] (M : Matrix A B K) (f : J → B) (r : J → A)
    (h : IsUnit (Matrix.of fun j i => M (r i) (f j))) : Fintype.card J ≤ M.rank := by
  let D := M.submatrix r (Equiv.refl B)
  calc
    Fintype.card J = (Matrix.of fun j i => M (r i) (f j)).rank :=
      (rank_of_isUnit _ h).symm
    _ ≤ Dᵀ.rank := rank_submatrix_le f (Equiv.refl J) Dᵀ
    _ = D.rank := rank_transpose D
    _ ≤ M.rank := rank_submatrix_le r (Equiv.refl B) M

namespace Index

variable {S Z J H K F : Type} [Fintype S] [Fintype J] [Fintype H] [Fintype Z]
    [Field K] [Field F] [Algebra F K] (d : Index S J H)
    {B C : Matrix (S ⊕ Z) S K} {u : J → S ⊕ Z} {r : H → J ⊕ Z}
    {x : d.Data Z → K} {M : Finset (d.Kept Z)} {α β γ : ℕ}

theorem exact_ranks (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (he : d.output x = entries B C)
    (hu : IsUnit (square (d.left x) u)) (hr : IsUnit (square (d.rightPart x) r)) :
    finrank K (solution B (d.slope x)) = d.k ∧
    finrank K (solution C (d.slope x)) = d.t := by
  have hm := lower_rank (d.vert x) d.f u hu
  have hn := lower_rank (d.horiz x) d.g (Sum.map d.f id ∘ r) hr
  obtain ⟨h₁,h₂⟩ := d.identify hc he
  rw [h₁] at hm
  rw [h₂] at hn
  have ha := shift_size B (d.slope x)
  have hb := shift_size C (d.slope x)
  have hf := spare_count d.hf
  have hg := spare_count d.hg
  obtain ⟨_,h₃,h₄⟩ := d.limits hc he
  unfold k t at *
  exact ⟨by omega,by omega⟩

theorem table (L : Links d.p)
    (hu : IsUnit (square (d.left x) u)) (hr : IsUnit (square (d.rightPart x) r))
    (h : L.constrained F (d.slope x) (d.vector x))
    (hp : labels F (d.output x) (d.output x ∘ d.stored u r) M (L.extra (d.vector x)))
    (ha : #L.A+α = Fintype.card S) (hb : β+1+#L.B = Fintype.card S+#L.H+#L.C)
    (hg : γ+#L.H = α+β)
    (hm : γ + Fintype.card (d.Kept Z) = Fintype.card (Keys S Z) + #L.C) :
    let w := Sum.elim (d.slope x) (d.vector x)
    ExactCost F (d.slope x) α ∧ ExactCost F (d.vector x) β ∧ ExactCost F w γ ∧
    Table F w (d.output x ∘ d.stored u r) M γ ∧
    (#M = #L.C → ∀ i, w i ∈ known F (Set.range (d.output x))) := by
  obtain ⟨T,inst,t,hc,hi,ht,he⟩ := hp
  letI := inst
  have hc' := card_le_univ M
  rw [Fintype.card_coe] at hc
  let w := Sum.elim (d.slope x) (d.vector x)
  have hj (W : Subfield K) (hx : ∀ i, w i ∈ W)
      (hs : ∀ i, (d.output x ∘ d.stored u r) i ∈ W) : ∀ i, d.output x i ∈ W :=
    d.reconstruct u r x W hu hr (fun i => hx (.inl i)) (fun i => hx (.inr i)) hs
  obtain ⟨hf,hk⟩ := L.upper h (d.vector_one x) ha hb hg
  obtain ⟨h₁,h₂⟩ := all_subsets (M := M) hf hi (by omega) hj
    (fun W hw => ht W (fun i => hw (.inr i.val)))
    (fun W hW hw => he W hW (fun i => hw (.inr i.val)))
  obtain ⟨h₃,h₄,h₅⟩ := hk h₁
  refine ⟨h₃,h₄,h₅,h₂,?_⟩
  intro e
  have he' := h₂.all
  rw [show γ + (Fintype.card (d.Kept Z) - #M) = Fintype.card (Keys S Z) by omega] at he'
  have hi' : AlgebraicIndependent F (d.output x) := hi.comp Sum.inl Sum.inl_injective
  exact Entries.algebraic hi' he' hj

end Index
end Gross.Spectrum
