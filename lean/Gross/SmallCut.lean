import Gross.SmallMotion

/-! A proper subgroup of small index has a nonempty invariant set of at most three letters. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev cut (H : Subgroup (Perm α)) (p : α → Prop) :=
  H.comap (ofSubtype (p := fun z => ¬p z))

abbrev asPerm (K : Subgroup (alternatingGroup α)) :=
  K.map (alternatingGroup α).subtype

lemma contains_small {H : Subgroup (Perm α)} (hc : 8 ≤ card α)
    (hi : H.index < card α) : alternatingGroup α ≤ H := by
  let K := H.comap (alternatingGroup α).subtype
  have hs : K = ⊤ := by
    by_contra h
    have he : K.index ≤ H.index := pull_bound _ _
    exact hi.not_ge ((proper_index hc h).trans he)
  intro g hg
  have e : (⟨g,hg⟩ : alternatingGroup α) ∈ K := by rw [hs];exact mem_top _
  exact e

lemma cut_even {H : Subgroup (Perm α)} (he : H ≤ alternatingGroup α)
    (p : α → Prop) : cut H p ≤ alternatingGroup {z // ¬p z} := by
  intro k hk
  have h : ofSubtype k ∈ alternatingGroup α := he hk
  rw [mem_alternatingGroup,sign_ofSubtype] at h
  exact mem_alternatingGroup.mpr h

lemma even_lower (hc : 2 ≤ card α) {H : Subgroup (Perm α)}
    (he : H ≤ alternatingGroup α) : 2 ≤ H.index := by
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hl : H.index ≠ 0 := index_ne_zero_of_finite
  by_contra! h
  have ht : H = ⊤ := index_eq_one.mp (by omega)
  have ha : alternatingGroup α = ⊤ := top_unique (ht ▸ he)
  have e : (alternatingGroup α).index = 2 := alternatingGroup.index_eq_two
  exact (by decide : (2:ℕ) ≠ 1) (e.symm.trans (index_eq_one.mpr ha))

theorem small_cut (hc : 39 ≤ card α) (ha : card α ≤ 42)
    {K : Subgroup (alternatingGroup α)} (hne : K ≠ ⊤) (hi : K.index ≤ 11480) :
    ∃ p : α → Prop, 1 ≤ card {z // p z} ∧ card {z // p z} ≤ 3 ∧
      2 ≤ (cut (asPerm K) p).index ∧
      (cut (asPerm K) p).index * (card α).choose (card {z // p z}) ≤ 2*K.index := by
  have ee : (asPerm K).index = 2*K.index := doubled_index (by omega) K
  obtain ⟨p,hp,hn,hr⟩ := invariant_set (H := asPerm K) (by omega)
    (by omega) (impossible_trans hc ha hne hi)
  rw [Nat.card_eq_fintype_card] at hr
  refine ⟨p,Fintype.card_pos_iff.mpr hn,hr,?_,?_⟩
  · exact even_lower (by rw [card_subtype_compl];omega) (cut_even (map_subtype_le K) p)
  · exact (restriction_cost hp).trans (le_of_eq ee)

end Gross.Permutation
