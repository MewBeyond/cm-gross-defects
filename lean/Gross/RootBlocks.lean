import Gross.RootChain

/-! How many labels a single step can remove from the retained alternating group. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

/-- The current subgroup realizes even permutations of n marked letters.
Among those letters at least m must be fixed by the final subgroup. -/
def Targets (H F : Subgroup (Perm α)) (n m : ℕ) : Prop :=
  ∃ (β : Type) (_ : Fintype β) (_ : DecidableEq β) (e : Letters α β) (s : Finset β),
    card β = n ∧ m ≤ s.card ∧ Retains H e ∧ ∀ x ∈ s, Fixed F (e.lab x)

variable {β : Type} [Fintype β] [DecidableEq β] {J F : Subgroup (Perm α)}
    {e : Letters α β} {s : Finset β} {m : ℕ}

omit [DecidableEq β] in
lemma count_after (p : β → Prop) (s : Finset β) :
    s.card - card {x // p x} ≤ (s.subtype (fun z => ¬p z)).card := by
  have ht := Finset.filter_card_add_filter_neg_card_eq_card (s := s) p
  have hk : (s.filter p).card ≤ card {x // p x} := by
    rw [Fintype.card_subtype]
    exact Finset.card_le_card (Finset.filter_subset_filter p (Finset.subset_univ _))
  rw [Finset.card_subtype]
  omega

omit [Fintype α] [DecidableEq α] in
lemma mark_after {p : β → Prop} (hr : Retains J (omitSet e p))
    (hs : m ≤ s.card) (hf : ∀ x ∈ s, Fixed F (e.lab x)) :
    Targets J F (card β - card {x // p x}) (m - card {x // p x}) := by
  refine ⟨_,inferInstance,inferInstance,omitSet e p,s.subtype (fun z => ¬p z),
    card_subtype_compl p,?_,hr,?_⟩
  · exact (Nat.sub_le_sub_right hs _).trans (count_after _ s)
  exact fun z hz => hf z.val (Finset.mem_subtype.mp hz)

omit [Fintype α] [DecidableEq α] in
lemma final_letter (hc : 39 ≤ card β) (ha : card β ≤ 42)
    (ht : test J e ≠ ⊤) (hi : (test J e).index ≤ 574)
    (hs : m ≤ s.card) (hf : ∀ x ∈ s, Fixed F (e.lab x)) :
    Targets J F (card β - 1) (m - 1) := by
  obtain ⟨p,hr,hb,hl,he⟩ := small_cut hc ha ht (by omega)
  obtain ⟨hp,hk⟩ := last_cut_bound hc hi hr hb hl he
  have ht' := full_cut (e := e) (J := J) (p := p)
    (by rw [card_subtype_compl]; omega) (by rw [card_subtype_compl];exact hk)
  have hm := mark_after ht' hs hf
  rw [hp] at hm
  exact hm

omit [Fintype α] [DecidableEq α] in
lemma bounded_loss (hc : 40 ≤ card β) (ha : card β ≤ 42) (hm : m ≤ 3)
    (ht : test J e ≠ ⊤) (hi : (test J e).index < (card β).choose m)
    (hs : m ≤ s.card) (hf : ∀ x ∈ s, Fixed F (e.lab x)) :
    ∃ b, 0 < b ∧ b < m ∧ (card β).choose b ≤ (test J e).index ∧
      Targets J F (card β-b) (m-b) := by
  obtain ⟨p,hr,hb,hl,he⟩ := small_cut (by omega) ha ht
    (hi.le.trans (cap_three (by omega) ha hm))
  obtain ⟨h1,h2,h3⟩ := cut_bound hc ha hm hi hr hb hl he
  have hn := card_subtype_compl p
  by_cases hu : test J (omitSet e p) = ⊤
  · exact ⟨_,hr,h1,h2,mark_after (full hu) hs hf⟩
  have hi' := index_cut (J := J) e p
  have lo := proper_index (by omega) hu
  obtain ⟨hp,hm3,hk,hb2⟩ := h3 (by omega)
  have ht' := final_letter (e := omitSet e p) (J := J) (F := F) (m := m-1)
    (s := s.subtype (fun z => ¬p z)) (by omega) (by omega) hu (hi'.trans hk)
    (by have hh := count_after p s;omega)
    (fun z hz => hf z.val (Finset.mem_subtype.mp hz))
  rw [hn,hp,Nat.sub_sub,Nat.sub_sub] at ht'
  exact ⟨2,by decide,by omega,hb2,ht'⟩

end Gross.Permutation
