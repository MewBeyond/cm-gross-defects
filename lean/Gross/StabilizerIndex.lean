import Gross.OrbitIndex

/-! Removing one letter and comparing indices in successive symmetric groups. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

lemma size_away (x : α) : card {z // z ≠ x} = card α - 1 := by
  rw [card_subtype_compl (fun z => z = x),card_subtype_eq]

abbrev liftAway (x : α) : Perm {z // z ≠ x} →* Perm α :=
  ofSubtype (p := fun z => z ≠ x)

omit [Fintype α] in
lemma away_fix (x : α) (g : Perm {z // z ≠ x}) : liftAway x g x = x :=
  ofSubtype_apply_of_not_mem g (not_not.mpr rfl)

omit [Fintype α] in
lemma away_range {x : α} {g : Perm α} (h : g x = x) :
    ∃ k : Perm {z // z ≠ x}, liftAway x k = g := by
  have hp : ∀ z, g z ≠ x ↔ z ≠ x := by
    intro z
    have hz : g z = x ↔ z = x := ⟨fun e => g.injective (e.trans h.symm),by rintro rfl; exact h⟩
    exact not_congr hz
  refine ⟨g.subtypePerm hp,ofSubtype_subtypePerm hp ?_⟩
  rintro z hz rfl
  exact hz h

omit [DecidableEq α] in
lemma perm_size (H : Subgroup (Perm α)) : H.index * Nat.card H = (card α).factorial := by
  rw [index_mul_card,Nat.card_perm,Nat.card_eq_fintype_card]

lemma card_trans {H : Subgroup (Perm α)} (ht : Trans H) (x : α) :
    Nat.card H = card α * Nat.card (H.comap (liftAway x)) := by
  choose r hr er using ht x
  let K := H.comap (liftAway x)
  let b : α × K → H := fun z => ⟨r z.1 * liftAway x z.2.val,H.mul_mem (hr _) z.2.property⟩
  have ev (y : α) (k : K) : (b (y,k)).val x = y := by
    change (r y * liftAway x k.val) x = y
    rw [mul_apply,away_fix,er]
  have hi : Function.Injective b := by
    rintro ⟨y,k⟩ ⟨z,l⟩ e
    have eq : y = z := by rw [← ev y k,← ev z l,e]
    subst z
    have ee : r y * liftAway x k.val = r y * liftAway x l.val := congrArg Subtype.val e
    exact Prod.ext rfl (Subtype.ext (ofSubtype_injective (mul_left_cancel ee)))
  have hs : Function.Surjective b := by
    intro u
    let y := u.val x
    obtain ⟨k,hk⟩ := away_range (x := x) (g := (r y)⁻¹ * u.val) (by
      rw [mul_apply,show u.val x = y from rfl]
      exact (Equiv.Perm.inv_eq_iff_eq).mpr (er y).symm)
    have hK : k ∈ K := by
      change liftAway x k ∈ H
      rw [hk]
      exact H.mul_mem (H.inv_mem (hr _)) u.property
    refine ⟨(y,⟨k,hK⟩),Subtype.ext ?_⟩
    change r y * liftAway x k = u.val
    rw [hk,mul_inv_cancel_left]
  have e := Nat.card_congr (Equiv.ofBijective b ⟨hi,hs⟩)
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α := α)] at e
  exact e.symm

end Gross.Permutation
