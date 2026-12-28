import Gross.Budget

/-! Recording degrees when arbitrary sublists of the stored data are supplied. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter

namespace Entries

variable {X Y P T K F : Type} [Field K] [Field F] [Algebra F K]
    [Fintype Y] [Fintype P] [Fintype T]
    {x : X → K} {y : Y → K} {p : P → K} {t : T → K} {M : Finset P} {γ : ℕ}

def supplied (x : X → K) (p : P → K) (I : Finset P) : X ⊕ ↥I → K :=
  Sum.elim x (fun i => p i)

def Table (F : Type) [Field F] [Algebra F K] (x : X → K) (p : P → K)
    (M : Finset P) (γ : ℕ) : Prop :=
  ∀ I : Finset P, ExactCost F (supplied x p I) (γ + #(I \ M))

theorem Table.all (h : Table F x p M γ) :
    Fits F (supplied x p univ) (γ + (Fintype.card P - #M)) := by
  have e := (h univ).2
  rw [card_sdiff_of_subset (subset_univ _),card_univ] at e
  exact e

/-- Exact equality of the storage bound forces every entry outside M
to increase the degree, even if supplied last. -/
theorem all_subsets
    (hx : Fits F x γ) (hi : AlgebraicIndependent F (Sum.elim y t))
    (hγ : γ + (Fintype.card P - #M) = Fintype.card Y + Fintype.card T)
    (hr : ∀ W : Subfield K, (∀ i, x i ∈ W) → (∀ i, p i ∈ W) → ∀ i, y i ∈ W)
    (ht : ∀ W : Subfield K, (∀ i, x i ∈ W) → ∀ i, t i ∈ W)
    (hm : ∀ W : Subfield K, known F ∅ ≤ W → (∀ i, x i ∈ W) → ∀ i ∈ M, p i ∈ W) :
    Costs F x γ ∧ Table F x p M γ := by
  have lb (I : Finset P) : Costs F (supplied x p I) (γ + #(I \ M)) := by
    intro A inst a ha
    let B := univ \ (I ∪ M)
    let b : A ⊕ ↥B → K := Sum.elim a (fun i => p i)
    let W := known F (Set.range b)
    have inc : Set.range a ⊆ Set.range b := by
      rintro _ ⟨j,rfl⟩
      exact ⟨.inl j,rfl⟩
    have h (i) : x i ∈ W := known_mono inc (ha (.inl i))
    have he (i) : p i ∈ W := by
      by_cases e : i ∈ I ∪ M
      · rcases mem_union.mp e with e|e
        · exact known_mono inc (ha (.inr ⟨i,e⟩))
        exact hm W (known_mono (Set.empty_subset _)) h i e
      exact known_mem F ⟨.inr ⟨i,mem_sdiff.mpr ⟨mem_univ _,e⟩⟩,rfl⟩
    have hc := independent_cost hi _ b (Sum.rec (hr W h he) (ht W h))
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_coe,
      show #B = Fintype.card P - #(I ∪ M) by
        unfold B; rw [card_sdiff_of_subset (subset_univ _),card_univ]] at hc
    have hh : #(I \ M) + #M = #(I ∪ M) := by
      rw [← card_union_of_disjoint sdiff_disjoint,sdiff_union_self_eq_union]
    have := card_le_univ (I ∪ M)
    omega
  refine ⟨?_,fun I => ⟨lb I,?_⟩⟩
  · intro A inst a ha
    have hc := lb ∅ A a (by
      rintro (i|i)
      · exact ha i
      exact (notMem_empty i.val i.2).elim)
    simpa using hc
  obtain ⟨A,inst,a,ha,he⟩ := hx
  letI := inst
  let b : A ⊕ ↥(I \ M) → K := Sum.elim a (fun i => p i)
  let W := known F (Set.range b)
  have h (i) : x i ∈ W := by
    apply known_mono _ (he i)
    rintro _ ⟨j,rfl⟩
    exact ⟨.inl j,rfl⟩
  refine ⟨_,inferInstance,b,by rw [Fintype.card_sum,Fintype.card_coe]; omega,?_⟩
  rintro (i|i)
  · exact h i
  by_cases e : i.val ∈ M
  · exact hm W (known_mono (Set.empty_subset _)) h i e
  exact known_mem F ⟨.inr ⟨i.val,mem_sdiff.mpr ⟨i.2,e⟩⟩,rfl⟩

/-- At saturation no new transcendental coordinate can occur. -/
theorem algebraic (hi : AlgebraicIndependent F y)
    (h : Fits F (supplied x p univ) (Fintype.card Y))
    (hr : ∀ W : Subfield K, (∀ i, x i ∈ W) → (∀ i, p i ∈ W) → ∀ i, y i ∈ W) :
    ∀ i, x i ∈ known F (Set.range y) := by
  intro i
  by_contra hn
  have hh : AlgebraicIndependent F (Sum.elim (fun _ : Unit => x i) y) :=
    hi.sumElim (algebraicIndependent_unique_type_iff.mpr hn)
  obtain ⟨A,inst,a,ha,he⟩ := h
  letI := inst
  have hc := independent_cost hh A a (by
    rintro (_|j)
    · exact he (.inl i)
    exact hr _ (fun i => he (.inl i)) (fun i => he (.inr ⟨i,mem_univ i⟩)) j)
  rw [Fintype.card_sum,Fintype.card_unit] at hc
  omega

end Entries
end Gross.Spectrum
