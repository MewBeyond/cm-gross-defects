import Gross.RootSums

/-! Each sum of a new block has degree bounded by the corresponding binomial coefficient. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Equiv Equiv.Perm Fintype

variable {α : Type} [Fintype α] [DecidableEq α]
    {v : α → K} {E D : IntermediateField ℚ K}

omit [Fintype α] [DecidableEq α] in
lemma raise_roots (h : ∀ i, IsAlgebraic E (v i)) (he : E ≤ D) :
    ∀ i, IsAlgebraic D (v i) :=
  fun i => alg_field.mpr (known_mono he (alg_field.mp (h i)))

omit [Fintype α] [DecidableEq α] in
lemma sum_alg (h : ∀ i, IsAlgebraic E (v i)) (s : Finset α) :
    IsAlgebraic E (∑ i ∈ s, v i) := by
  rw [alg_field]
  exact (known ℚ (E : Set K)).sum_mem (fun i _ => alg_field.mp (h i))

theorem degree_sum [IsAlgClosed K] (h : ∀ i, IsAlgebraic D (v i))
    (hi : Function.Injective v) (hv : Stable D v)
    (s c : Finset α) (hsc : Disjoint s c) (hc : ∀ i ∈ c, v i ∈ D) :
    (minpoly D (∑ i ∈ s, v i)).natDegree ≤ (card α-c.card).choose s.card := by
  let t := (cᶜ.powersetCard s.card).image (fun b => ∑ i ∈ b, v i)
  have ht : t.card ≤ (card α-c.card).choose s.card :=
    Finset.card_image_le.trans (by rw [Finset.card_powersetCard,Finset.card_compl])
  apply le_trans _ ht
  apply orbit_degree (sum_alg h s)
  intro σ hσ
  obtain ⟨g,hg⟩ := hv σ hσ
  have hf : ∀ i ∈ c, g i = i := fun i hmem => hi ((hg i).symm.trans (hσ _ (hc i hmem)))
  refine Finset.mem_image.mpr ⟨s.map g.toEmbedding,Finset.mem_powersetCard.mpr
    ⟨?_,Finset.card_map _⟩,(map_block hg s).symm⟩
  intro i him
  obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp him
  rw [Finset.mem_compl]
  change g j ∉ c
  intro e
  have ej : g j = j := g.injective (hf _ e)
  exact Finset.disjoint_left.mp hsc hj (ej ▸ e)

end Gross.LogTower
