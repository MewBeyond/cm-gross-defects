import Gross.Additional

/-! The exact joint degree rules out rank drops and fixes both marginal degrees. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Submodule Finset CrossBlock

variable {S Z K F : Type} [Fintype S] [Fintype Z] [Field K] [Field F] [Algebra F K]
  {p : S} {B C : Matrix (S ⊕ Z) S K} {a b : S → K} {α β γ k t : ℕ}

theorem exact_triple (d : Links p) (h : d.constrained F a b) (hp : b p = 1)
    (hf : AlgebraicIndependent F (Sum.elim (entries B C) (d.extra b)))
    (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : b ∈ solution B a) (hn : ∀ j, b j ≠ 0)
    (hk : 0 < k) (h1 : k ≤ t + Fintype.card Z) (h2 : t ≤ k + Fintype.card Z)
    (hl : k ≤ finrank K (solution B a)) (hr : t ≤ finrank K (solution C a))
    (ha : #d.A+α = Fintype.card S) (hb : β+1+#d.B = Fintype.card S+#d.H+#d.C)
    (hg : γ+#d.H = α+β)
    (he : γ = Fintype.card S + (price k t (Fintype.card Z) - k) + #d.C) :
    finrank K (solution B a) = k ∧ finrank K (solution C a) = t ∧
    ExactCost F a α ∧ ExactCost F b β ∧ ExactCost F (Sum.elim a b) γ := by
  obtain ⟨hup,hlo⟩ := d.upper h hp ha hb hg
  have hj := joint_extra B C a b (fun i : ↥d.C => i.val) hf hc hv hn (by omega)
  dsimp only at hj
  rw [Fintype.card_coe] at hj
  have hq := hup.bound hj
  obtain ⟨h3,h4⟩ := Bilateral.strict_budget hk h1 h2 hl hr (Bilateral.gap B C a hc) (by omega)
  rw [h3,h4,← he] at hj
  exact ⟨h3,h4,hlo hj⟩

end Gross.Spectrum
