import Gross.ExpGraph

/-! Algebraic input logs and numerical Schanuel over a general field.
Only the inverse numerical inequality is used. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open AlgebraicIndependent Exponential
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [CharZero K]

/-- Logarithms of all nonzero algebraic elements in the ambient field. -/
def base (L : K → K) : Set K :=
  {x | ∃ a : K, a ≠ 0 ∧ IsAlgebraic ℚ a ∧ L a = x}

/-- Independence of y's logarithms modulo those of algebraic arguments. -/
def Free (L : K → K) {S : Type} (y : S → K) : Prop :=
  ∀ (J : Type) [Fintype J] (b : J → K), (∀ i, b i ∈ base L) →
    LinearIndependent ℚ b → LinearIndependent ℚ (Sum.elim b (L ∘ y))

/-- Inverse version of the numerical inequality together with the
multiplicative consequence of a zero logarithm. -/
structure Input (L : K → K) : Prop where
  graph : ∀ (S : Type) [Fintype S] (y : S → K), (∀ i, y i ≠ 0) →
    LinearIndependent ℚ (L ∘ y) →
    Costs ℚ (Sum.elim y (L ∘ y)) (Fintype.card S)
  clear : ∀ (S : Type) [Fintype S] (y : S → K) (c : S → ℤ), (∀ i, y i ≠ 0) →
    (∑ i, c i • L (y i)) = 0 → (∏ i, (y i)^(c i)) ∈ known ℚ ∅

variable {L : K → K} {S : Type} [Fintype S] {y : S → K}

/-- The relative numerical bound for an arbitrary tuple that is free
modulo the base. The base may be infinitely generated. -/
theorem relative (H : Input L) (hn : ∀ i, y i ≠ 0) (hf : Free L y) :
    Costs (IntermediateField.adjoin ℚ (base L)) (Sum.elim y (L ∘ y))
      (Fintype.card S) := by
  intro P _ g hg
  obtain ⟨U,hu,hfin,hi,hc⟩ := finite_support hg
  let B := U ∩ base L
  letI : Fintype B := (hfin.inter_of_left (base L)).fintype
  let b := (Subtype.val : B → K)
  have hB : AlgebraicIndependent ℚ b :=
    matroid_indep_iff.mp (hi.subset (show B ⊆ U from Set.inter_subset_left))
  have hb (i : B) : b i ∈ base L := i.property.2
  have h := hf B b hb hB.linearIndependent
  choose a ha hq he using (show ∀ i, ∃ t, t ≠ 0 ∧ IsAlgebraic ℚ t ∧ L t = b i from hb)
  have eq : Sum.elim b (L ∘ y) = L ∘ Sum.elim a y := by
    funext j
    cases j with
    | inl i => exact (he i).symm
    | inr _ => rfl
  rw [eq] at h
  let w := Sum.elim b g
  have inc : U ⊆ Set.range w := by
    intro v hv
    rcases hu hv with hx|⟨i,rfl⟩
    · exact ⟨.inl ⟨v,hv,hx⟩,rfl⟩
    exact ⟨.inr i,rfl⟩
  have e : Fintype.card (B ⊕ S) ≤ Fintype.card (B ⊕ P) := by
    apply H.graph (B ⊕ S) (Sum.elim a y) (Sum.rec ha hn) h _ w
    rintro ((i|i)|(i|i))
    · exact include_alg (hq i)
    · exact known_mono inc (hc (.inl i))
    · change L (a i) ∈ known ℚ (Set.range w)
      rw [he]
      exact known_mem ℚ ⟨.inl i,rfl⟩
    · exact known_mono inc (hc (.inr i))
  simp only [Fintype.card_sum] at e
  omega

/-- Specialization to the normalized logarithm over the local field. -/
theorem local_input {p : ℕ} [Fact p.Prime] {A : Normalized p}
    (H : Exponential.Schanuel A) : Input A.value where
  graph := H.graph
  clear S inst y c hn h := by
    have hd (i) := zpow_ne_zero (c i) (hn i)
    have hz : A.value (∏ i, y i ^ c i) = 0 := by
      rw [A.total _ hd]
      simp only [fun i => powers A (hn i) (c i)]
      exact h
    exact zero_log (Finset.prod_ne_zero_iff.mpr fun i _ => hd i) hz ∅

end Gross.LogTower
