import Gross.RootOrbit

/-! A sum separates every block of at most three labels in the alternating action. -/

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

def Stable (E : IntermediateField ℚ K) (v : α → K) : Prop :=
  ∀ σ, Over E σ → ∃ g, Acts v σ g

omit [Fintype α] [DecidableEq α] in
lemma Stable.extend (h : Stable E v) (he : E ≤ D) : Stable D v :=
  fun σ hσ => h σ (fun _ hz => hσ _ (he hz))

omit [CharZero K] [Fintype α] [DecidableEq α] in
lemma map_block {σ : K ≃+* K} {g : Perm α} (ha : Acts v σ g) (s : Finset α) :
    σ (∑ i ∈ s, v i) = ∑ i ∈ s.map g.toEmbedding, v i := by
  rw [map_sum,Finset.sum_map]
  exact Finset.sum_congr rfl (fun i _ => ha i)

lemma sum_inclusion (hc : 8 ≤ card α) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E)
    {s t : Finset α} (hs : s.card ≤ 3) (ht : t.card ≤ 3)
    (he : (∑ i ∈ s, v i) = ∑ i ∈ t, v i) : s ⊆ t := by
  intro a ha
  by_contra hn
  obtain ⟨b,c,hb,hd,hbc⟩ := Permutation.apart (s ∪ t) (by
    have h := Finset.card_union_le s t
    omega)
  have ab : a ≠ b := by rintro rfl;exact hb (Finset.mem_union_left _ ha)
  have ac : a ≠ c := by rintro rfl;exact hd (Finset.mem_union_left _ ha)
  let g := swap a b * swap a c
  have hg' : g ∈ alternatingGroup α :=
    (isThreeCycle_swap_mul_swap_same ab ac hbc).mem_alternatingGroup
  obtain ⟨σ,_,act⟩ := hg hg'
  have hfix (r : Finset α) (h : r ⊆ s ∪ t) (hz : a ∉ r) :
      σ (∑ i ∈ r, v i) = ∑ i ∈ r, v i := by
    rw [map_sum]
    apply Finset.sum_congr rfl
    intro i hmem
    have ia : i ≠ a := by rintro rfl;exact hz hmem
    have ib : i ≠ b := by rintro rfl;exact hb (h hmem)
    have ic : i ≠ c := by rintro rfl;exact hd (h hmem)
    rw [act,show g = swap a b * swap a c from rfl,mul_apply,swap_apply_of_ne_of_ne ia ic,swap_apply_of_ne_of_ne ia ib]
  have fixed := hfix (s.erase a) ((Finset.erase_subset _ _).trans Finset.subset_union_left)
    (Finset.notMem_erase a s)
  rw [← Finset.sum_erase_add _ _ ha] at he
  have ee := congrArg σ he
  rw [map_add,fixed,hfix t Finset.subset_union_right hn,act,show g = swap a b * swap a c from rfl,mul_apply,swap_apply_left,
    swap_apply_of_ne_of_ne ac.symm hbc.symm] at ee
  exact ac (hi (add_left_cancel (he.trans ee.symm)))

theorem sum_separates (hc : 8 ≤ card α) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E)
    {s t : Finset α} (hs : s.card ≤ 3) (ht : t.card ≤ 3)
    (he : (∑ i ∈ s, v i) = ∑ i ∈ t, v i) : s = t :=
  Finset.Subset.antisymm (sum_inclusion hc hi hg hs ht he)
    (sum_inclusion hc hi hg ht hs he.symm)

def symmetric (v : α → K) (s : Finset α) (D : IntermediateField ℚ K) : Prop :=
  ∀ σ, Over D σ → ∃ g, Acts v σ g ∧ s.map g.toEmbedding = s

theorem symmetric_step (hc : 8 ≤ card α) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E) (hv : Stable D v)
    {s : Finset α} (hs : s.card ≤ 3) :
    symmetric v s (extend D (∑ i ∈ s, v i)) := by
  let h := step_extend D (∑ i ∈ s, v i)
  intro σ hσ
  obtain ⟨g,ha⟩ := hv σ (fun _ hx => hσ _ (h.le hx))
  refine ⟨g,ha,sum_separates hc hi hg ?_ hs ?_⟩
  · rwa [Finset.card_map]
  rw [← map_block ha]
  exact hσ _ h.mem

end Gross.LogTower
