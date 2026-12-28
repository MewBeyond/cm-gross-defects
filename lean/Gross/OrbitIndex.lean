import Gross.AlternatingIndex

/-! Restriction to invariant subsets of a finite permutation action. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

def Trans (H : Subgroup (Perm α)) : Prop :=
  ∀ x y : α, ∃ g ∈ H, g x = y

def Fixed (H : Subgroup (Perm α)) (x : α) : Prop :=
  ∀ g ∈ H, g x = x

section Preservation

variable {H : Subgroup (Perm α)} {p : α → Prop} [DecidablePred p]

lemma preserve_bound (hp : ∀ g ∈ H, ∀ x, p (g x) ↔ p x) :
    (card α).choose (card {x // p x}) ≤ H.index := by
  let f : H → Perm {x // p x} × Perm {x // ¬p x} := fun g =>
    (g.val.subtypePerm (hp _ g.property),
      g.val.subtypePerm (fun x => not_congr (hp _ g.property x)))
  have hi : Function.Injective f := by
    intro g h e
    apply Subtype.ext
    apply Equiv.ext
    intro x
    by_cases hx : p x
    · exact congrArg (fun r => (r.1 ⟨x,hx⟩).val) e
    · exact congrArg (fun r => (r.2 ⟨x,hx⟩).val) e
  have hf := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_perm,Fintype.card_perm,card_subtype_compl] at hf
  have ht := H.index_mul_card
  rw [Nat.card_perm,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at ht
  have hz := Fintype.card_pos (α := H)
  apply Nat.le_of_mul_le_mul_right _ hz
  rw [ht]
  refine (Nat.mul_le_mul_left _ hf).trans ?_
  rw [← mul_assoc,Nat.choose_mul_factorial_mul_factorial (card_subtype_le _)]

end Preservation

end Gross.Permutation
