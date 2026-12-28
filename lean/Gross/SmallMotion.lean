import Gross.TwoTrans

/-! High transitivity by forgetting letters. Conjugation only sees the support. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

theorem agrees (r : ℕ) (hc : 31+r ≤ card α) {H : Subgroup (Perm α)}
    (ha0 : card α ≤ 42) (hhi : H.index ≤ 22960)
    (ht : 0 < r → Trans H) (s : Finset α) (hs : s.card ≤ r) (g : Perm α) :
    ∃ h ∈ H, ∀ x ∈ s, h x = g x := by
  induction r generalizing α with
  | zero =>
    have he := Finset.card_eq_zero.mp (show s.card = 0 by omega)
    exact ⟨1,H.one_mem,by simp [he]⟩
  | succ r ih =>
    by_cases he : s = ∅
    · exact ⟨1,H.one_mem,by simp [he]⟩
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr he
    obtain ⟨a,ha,ea⟩ := ht (Nat.succ_pos _) x (g x)
    obtain ⟨b,eb⟩ := away_range (x := x) (g := a⁻¹*g) (by
      rw [mul_apply,← ea,inv_apply_self])
    let K := H.comap (liftAway x)
    have hb : K.index ≤ 22960 := (pull_bound H _).trans hhi
    have es := size_away x
    let t := s.subtype (fun z => z ≠ x)
    have et : t.card ≤ r := by
      unfold t
      rw [Finset.card_subtype, Finset.filter_ne',Finset.card_erase_of_mem hx]
      omega
    obtain ⟨k,hkK,ek⟩ := ih (by omega) (by omega) hb
      (fun _ => trans_away (ht (Nat.succ_pos _)) (by omega) ha0 hhi x) t et b
    refine ⟨a * liftAway x k,H.mul_mem ha hkK,?_⟩
    intro z hz
    by_cases hez : z = x
    · rw [hez,mul_apply,away_fix,ea]
    have ee := ek ⟨z,hez⟩ (Finset.mem_subtype.mpr hz)
    have ez : liftAway x k z = liftAway x b z := by
      rw [liftAway,ofSubtype_apply_of_mem (a := z) k hez,ofSubtype_apply_of_mem (a := z) b hez,ee]
    rw [mul_apply,ez,eb,mul_apply,apply_inv_self]

lemma conj_agree (f g h : Perm α)
    (he : ∀ x ∈ f.support, h x = g x) :
    g * f * g⁻¹ = h * f * h⁻¹ := by
  let c := h⁻¹*g
  have ec : ∀ x ∈ f.support, c x = x := by
    intro x hx
    change (h⁻¹*g) x = _
    rw [mul_apply,← he x hx,inv_apply_self]
  have hc : c * f = f * c := by
    apply Equiv.ext
    intro x
    change c (f x) = f (c x)
    by_cases hx : x ∈ f.support
    · rw [ec _ (apply_mem_support.mpr hx),ec _ hx]
    have ho : c x ∉ f.support := fun e => hx ((c.injective (ec _ e)).symm ▸ e)
    rw [notMem_support.mp hx,notMem_support.mp ho]
  have eg : g = h * c := (mul_inv_cancel_left _ _).symm
  rw [eg,mul_inv_rev,mul_assoc h c f,hc,← mul_assoc,← mul_assoc,mul_inv_cancel_right]

lemma nontrivial_eight (hc : 8 ≤ card α) {H : Subgroup (Perm α)} (hi : H.index ≤ 22960) :
    ∃ f ∈ H, f ≠ 1 ∧ f.support.card ≤ 8 := by
  obtain ⟨s,_,hs⟩ := Finset.exists_subset_card_eq
    (show 8 ≤ (Finset.univ : Finset α).card by simpa using hc)
  let p := fun z => z ∈ s
  let K := H.comap (ofSubtype (p := p))
  have hn : K ≠ ⊥ := by
    intro e
    have he : K.index ≤ 22960 := (pull_bound H _).trans hi
    have hc' : card {z // p z} = 8 := (Fintype.card_coe s).trans hs
    rw [e,index_bot,Nat.card_perm,Nat.card_eq_fintype_card,hc'] at he
    exact (by decide : ¬ Nat.factorial 8 ≤ 22960) he
  rw [ne_eq,eq_bot_iff_forall] at hn
  push_neg at hn
  obtain ⟨k,hk,hk1⟩ := hn
  refine ⟨ofSubtype k,hk,fun e => hk1 (ofSubtype_injective (e.trans (map_one _).symm)),?_⟩
  rw [support_ofSubtype,Finset.card_map]
  exact (Finset.card_le_univ _).trans (le_of_eq ((Fintype.card_coe s).trans hs))

theorem impossible_trans (hc : 39 ≤ card α) {K : Subgroup (alternatingGroup α)}
    (ha : card α ≤ 42) (hne : K ≠ ⊤) (hi : K.index ≤ 11480) :
    ¬ Trans (K.map (alternatingGroup α).subtype) := by
  intro ht
  let H := K.map (alternatingGroup α).subtype
  have he : H.index = 2 * K.index := doubled_index (by omega) _
  obtain ⟨f,hf,hne',hs⟩ := nontrivial_eight (H := H) (by omega) (by omega)
  obtain ⟨v,hv,rfl⟩ := mem_map.mp hf
  have hc' : v ∈ K.normalCore := by
    intro g
    obtain ⟨h,hh,eh⟩ := agrees 8 (H := H) (by omega) (by omega) (by omega)
      (fun _ => ht) _ hs g.val
    obtain ⟨w,hw,rfl⟩ := mem_map.mp hh
    have ee : g * v * g⁻¹ = w * v * w⁻¹ := Subtype.ext (conj_agree v.val g.val w.val eh)
    rw [ee]
    exact K.mul_mem (K.mul_mem hw hv) (K.inv_mem hw)
  rw [proper_core (by omega) hne,mem_bot] at hc'
  exact hne' (congrArg Subtype.val hc')

end Gross.Permutation
