import Gross.InvariantSet

/-! Tracking actions on successive complements and imposing a sparse pair relation. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

variable {β : Type} [Fintype β] [DecidableEq β] {H : Subgroup (Perm α)}
    {K : Subgroup (Perm β)} {e : β ↪ α}

def Lifted (H : Subgroup (Perm α)) (K : Subgroup (Perm β)) (e : β ↪ α) : Prop :=
  ∀ k ∈ K, ∃ h ∈ H, ∀ z, h (e z) = e (k z)

omit [Fintype α] [DecidableEq α] [Fintype β] in
lemma keep_away (hc : Lifted H K e) (x : β) :
    Lifted H (off K x) ((Function.Embedding.subtype _).trans e) := by
  intro k hk
  obtain ⟨h,hh,he⟩ := hc (liftAway x k) hk
  refine ⟨h,hh,?_⟩
  intro z
  change h (e z.val) = e (k z).val
  rw [he,liftAway,ofSubtype_apply_of_mem (a := z.val) k z.property]

def Few (H : Subgroup (Perm α)) (x y : α) : Prop :=
  x ≠ y ∧ ∃ p : α → Prop, Nat.card {z // p z} ≤ 3 ∧ ∀ h ∈ H, h x = x → p (h y)

omit [DecidableEq α] in
lemma transport {x y : α} (hf : Few H x y) (hl : Lifted H K e)
    (g : Perm α) (hg : g ∈ H) (u v : β) (hc : 25 ≤ card β) (hu : g x = e u) (hv : g y = e v) :
    ∃ a : {z // z ≠ u}, 8 * (off (off K u) a).index ≤ (off K u).index := by
  obtain ⟨hne,p,hp,hf'⟩ := hf
  rw [Nat.card_eq_fintype_card] at hp
  have hvu : v ≠ u := fun h => hne (g.injective (by rw [hu,hv,h]))
  let a : {z // z ≠ u} := ⟨v,hvu⟩
  refine ⟨a,?_⟩
  let q := fun z : {z // z ≠ u} => p (g⁻¹ (e z.val))
  have hq : card {z // q z} ≤ 3 := by
    let f : {z // q z} → {z // p z} := fun z => ⟨g⁻¹ (e z.val.val),z.property⟩
    have hi : Function.Injective f := by
      intro z w h
      exact Subtype.ext (Subtype.ext (e.injective ((g⁻¹).injective (congrArg Subtype.val h))))
    exact (Fintype.card_le_of_injective _ hi).trans hp
  have hh : ∀ k ∈ off K u, q (k a) := by
    intro k hk
    obtain ⟨h,hm,he⟩ := hl (liftAway u k) hk
    have hw := hf' _ (H.mul_mem (H.inv_mem hg) (H.mul_mem hm hg)) (by
      rw [mul_apply,mul_apply,hu,he,away_fix,← hu,inv_apply_self])
    rw [mul_apply,mul_apply,hv,he,liftAway,ofSubtype_apply_of_mem (a := v) k hvu] at hw
    exact hw
  have bound := cost_delete hh
  have lo := Nat.mul_le_mul_right (off (off K u) a).index
    (show 24 ≤ card {z // z ≠ u} by rw [size_away];omega)
  have hi := Nat.mul_le_mul_right (off K u).index hq
  omega

end Gross.Permutation
