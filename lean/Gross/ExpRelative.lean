import Gross.ExpGraph

/-! The numerical parameter inequality over the field of any set of
logarithms of algebraic elements. Neither the auxiliary inputs nor the
outputs of a presentation have an independence requirement. -/

noncomputable section
namespace Gross.Exponential

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open AlgebraicIndependent

variable {p : ℕ} [Fact p.Prime] {L : Normalized p}
    {S I : Type} [Fintype S] {x : S → ℚ_[p]} {a : I → ℚ_[p]}

theorem relative (H : Schanuel L) (ha : AlgebraicLogs L a) (hx : AlgebraicLogs L x)
    (hi : AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range a)) x) :
    Lower L (IntermediateField.adjoin ℚ (Set.range a)) x (Fintype.card S) := by
  intro J P _ _ y g hy h
  obtain ⟨U,hu,hfin,hm,he⟩ := finite_support h
  let B := U ∩ Set.range a
  let Z := U ∩ Set.range y
  letI : Fintype B := (hfin.inter_of_left (Set.range a)).fintype
  letI : Fintype Z := (hfin.inter_of_left (Set.range y)).fintype
  let b := (Subtype.val : B → ℚ_[p])
  let z := (Subtype.val : Z → ℚ_[p])
  have hB : AlgebraicIndependent ℚ b :=
    matroid_indep_iff.mp (hm.subset (show B ⊆ U from Set.inter_subset_left))
  have hZ : AlgebraicIndependent ℚ z :=
    matroid_indep_iff.mp (hm.subset (show Z ⊆ U from Set.inter_subset_left))
  have hbi : AlgebraicIndependent ℚ (Sum.elim x b) := by
    refine hB.sumElim_of_tower ?_ hi
    rintro _ ⟨i,rfl⟩
    exact ⟨⟨b i,IntermediateField.subset_adjoin ℚ _ i.property.2⟩,rfl⟩
  have hb : AlgebraicLogs L (Sum.elim x b) := by
    rintro (i|i)
    · exact hx i
    obtain ⟨j,hj⟩ := i.property.2
    change ∃ t : ℚ_[p], t ≠ 0 ∧ IsAlgebraic ℚ t ∧ L.value t = i.val
    rw [← hj]
    exact ha j
  have hz (i : Z) : z i ≠ 0 := by
    obtain ⟨j,hj⟩ := i.property.2
    exact fun h0 => hy j (hj.trans h0)
  have hc := mixed H hb hbi.linearIndependent hz hZ
  let w := Sum.elim b (Sum.elim z g)
  have inc : U ⊆ Set.range w := by
    intro v hv
    rcases hu hv with h'|h'|⟨i,rfl⟩
    · exact ⟨.inl ⟨v,hv,h'⟩,rfl⟩
    · exact ⟨.inr (.inl ⟨v,hv,h'⟩),rfl⟩
    · exact ⟨.inr (.inr i),rfl⟩
  have ht : Fintype.card (S ⊕ B) + Fintype.card Z ≤ Fintype.card (B ⊕ Z ⊕ P) := by
    apply hc _ w
    rintro ((i|i)|(i|i))
    · exact known_mono inc (he (.inl i))
    · exact known_mem ℚ ⟨.inl i,rfl⟩
    · exact known_mem ℚ ⟨.inr (.inl i),rfl⟩
    · obtain ⟨j,hj⟩ := i.property.2
      change L.value i.val ∈ known ℚ (Set.range w)
      rw [← hj]
      exact known_mono inc (he (.inr j))
  simp only [Fintype.card_sum] at ht
  omega

end Gross.Exponential
