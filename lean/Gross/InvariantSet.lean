import Gross.PartialOrbit

/-! An intransitive action has a small invariant set. Charging the action away from that set. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

def Keeps (H : Subgroup (Perm α)) (p : α → Prop) : Prop :=
  ∀ g ∈ H, ∀ x, p (g x) ↔ p x

def block (p : α → Prop) : Subgroup (Perm α) where
  carrier := {g | ∀ x, p (g x) ↔ p x}
  one_mem' := fun _ => Iff.rfl
  mul_mem' := fun {_ _} h k x => (h _).trans (k x)
  inv_mem' := by
    intro g h x
    have e := h (g⁻¹ x)
    rw [apply_inv_self] at e
    exact e.symm

lemma restriction_cost {H : Subgroup (Perm α)} {p : α → Prop}
    [DecidablePred p] (hp : Keeps H p) :
    (H.comap (ofSubtype (p := fun z => ¬p z))).index * (card α).choose (card {x // p x}) ≤
      H.index := by
  have hl : H ≤ block p := fun _ h => hp _ h
  have he : (card α).choose (card {x // p x}) ≤ (block p).index :=
    preserve_bound (H := block p) (p := p) (fun _ h => h)
  have hr : (ofSubtype (p := fun z => ¬p z)).range ≤ block p := by
    rintro _ ⟨u,rfl⟩ x
    by_cases hx : p x
    · rw [ofSubtype_apply_of_not_mem (a := x) u (not_not.mpr hx)]
    rw [ofSubtype_apply_of_mem (a := x) u hx]
    exact iff_of_false (u _).property hx
  rw [index_comap]
  exact (Nat.mul_le_mul (relIndex_le_of_le_right hr
    (show H.relIndex (block p) ≠ 0 from index_ne_zero_of_finite (H := H.subgroupOf (block p)))) he).trans
      (le_of_eq (relIndex_mul_index hl))

lemma choose_bound {n r : ℕ} (hn : 32 ≤ n) (hr : 4 ≤ r) (hk : r ≤ n/2) :
    22960 < n.choose r := by
  induction r,hr using Nat.le_induction with
  | base =>
    exact lt_of_lt_of_le (by decide : 22960 < Nat.choose 32 4) (Nat.choose_le_choose 4 hn)
  | succ i _ ih =>
    exact (ih (by omega)).trans_le (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma invariant_set (hc : 32 ≤ card α) {H : Subgroup (Perm α)}
    (hi : H.index ≤ 22960) (hn : ¬ Trans H) :
    ∃ p : α → Prop, Keeps H p ∧ Nonempty {z // p z} ∧ Nat.card {z // p z} ≤ 3 := by
  unfold Trans at hn
  push_neg at hn
  obtain ⟨x,y,hxy⟩ := hn
  let p : α → Prop := fun z => ∃ g ∈ H, g x = z
  have hp : Keeps H p := by
    intro g hg z
    constructor
    · rintro ⟨h,hh,e⟩
      exact ⟨g⁻¹*h,H.mul_mem (H.inv_mem hg) hh, by rw [mul_apply,e,inv_apply_self]⟩
    · rintro ⟨h,hh,e⟩
      exact ⟨g*h,H.mul_mem hg hh, by rw [mul_apply,e]⟩
  have aux : ∀ q : α → Prop, Keeps H q → Nat.card {z // q z} ≤ card α / 2 →
      Nat.card {z // q z} ≤ 3 := by
    intro q hq h
    rw [Nat.card_eq_fintype_card] at h ⊢
    by_contra! he
    exact (choose_bound hc he h).not_ge ((preserve_bound hq).trans hi)
  by_cases h : card {z // p z} ≤ card α/2
  · exact ⟨p,hp,⟨⟨x,1,H.one_mem,rfl⟩⟩,aux p hp (by rw [Nat.card_eq_fintype_card];exact h)⟩
  have hq : Keeps H (fun z => ¬p z) := fun g hg z => not_congr (hp g hg z)
  have hy : ¬p y := by rintro ⟨g,hg,e⟩;exact hxy g hg e
  exact ⟨_,hq,⟨⟨y,hy⟩⟩,aux _ hq (by rw [Nat.card_eq_fintype_card,card_subtype_compl];omega)⟩

end Gross.Permutation
