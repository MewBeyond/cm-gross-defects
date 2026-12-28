import Gross.Neighborhood
import Mathlib.NumberTheory.Padics.PadicNumbers

/-! The local spectrum over the original p-adic field, including the converse. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Submodule Finset CrossBlock
open scoped Topology

variable {S Z K F : Type} [Fintype S] [Fintype Z] [Field K] [Field F] [Algebra F K]
    {B C : Matrix (S ⊕ Z) S K} {a v : S → K} {p : S} {k t α β γ : ℕ}

theorem necessary
    (hf : AlgebraicIndependent F (entries B C)) (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B a) (hn : ∀ i, v i ≠ 0) (hp : v p = 1)
    (hl : finrank K (solution B a) = k) (hr : finrank K (solution C a) = t)
    (ha : ExactCost F a α) (hb : ExactCost F v β) (hg : ExactCost F (Sum.elim a v) γ) :
    allowed (Fintype.card S) k (price k t (Fintype.card Z)) α β γ := by
  have h0 : 1 ≤ finrank K (solution B a) := by
    by_contra! h
    have e := Submodule.finrank_eq_zero.mp (show finrank K (solution B a) = 0 by omega)
    have hz := (Submodule.mem_bot K).mp (show v ∈ (⊥ : Submodule K (S → K)) from e ▸ hv)
    exact hn p (congrFun hz p)
  have h := prices B C a hf hc v hv hn h0 (Bilateral.gap B C a hc)
  dsimp only at h
  rw [hl,hr] at h
  have hs := Fintype.card_pos_iff.mpr (show Nonempty S from ⟨p⟩)
  have h1 : Fits F v (Fintype.card S - 1) := by
    apply fits_free (fun _ : Unit => p) (Function.injective_of_subsingleton _)
    · intro i
      rw [hp]
      exact (known F ∅).one_mem
    rw [Fintype.card_unit]
    omega
  have hx := ha.2.bound h.1
  have hy := hg.2.bound h.2
  have hz := (ha.2.join hb.2).bound hg.1
  have hu := ha.1.card
  have he := h1.bound hb.1
  exact ⟨hx,hu,by omega,by omega,hy,hz⟩

/-- Every neighborhood of a marked solution contains precisely the indicated
degrees at fixed kernel dimensions. No field extension of the p-adics is used. -/
theorem spectrum {l : ℕ} [Fact l.Prime] [Algebra F ℚ_[l]] [Countable F]
    {B C : Matrix (S ⊕ Z) S ℚ_[l]} {a v : S → ℚ_[l]}
    (hf : AlgebraicIndependent F (entries B C)) (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B a) (hn : ∀ i, v i ≠ 0) (hp : v p = 1)
    (hl : finrank ℚ_[l] (solution B a) = k) (hr : finrank ℚ_[l] (solution C a) = t)
    (V : Set ((S → ℚ_[l]) × (S → ℚ_[l]))) (hV : V ∈ 𝓝 (a,v)) :
    allowed (Fintype.card S) k (price k t (Fintype.card Z)) α β γ ↔
    ∃ a' v' : S → ℚ_[l], (a',v') ∈ V ∧ v' ∈ solution B a' ∧ (∀ i, v' i ≠ 0) ∧ v' p = 1 ∧
      finrank ℚ_[l] (solution B a') = k ∧ finrank ℚ_[l] (solution C a') = t ∧
      ExactCost F a' α ∧ ExactCost F v' β ∧ ExactCost F (Sum.elim a' v') γ := by
  constructor
  · intro h
    have hd : Dense (known F (∅ : Set ℚ_[l]) : Set ℚ_[l]) := by
      apply (Padic.denseRange_ratCast l).mono
      rintro _ ⟨q,rfl⟩
      exact SubfieldClass.ratCast_mem _ q
    exact nearby hd hf hc hv hn hp hl hr h hV
  rintro ⟨a',v',_,hv',hn',hp',hl',hr',ha,hb,hg⟩
  exact necessary hf hc hv' hn' hp' hl' hr' ha hb hg

end Gross.Spectrum
