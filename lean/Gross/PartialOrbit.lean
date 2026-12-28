import Gross.StabilizerIndex

/-! Counting a fiber of the action and finding a translate of an ordered pair. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev off (H : Subgroup (Perm α)) (x : α) := H.comap (liftAway x)

omit [Fintype α] in
lemma point_code (H : Subgroup (Perm α)) (x : α) :
    ∃ code : H → off H x, ∀ g h : H, g.val x = h.val x → code g = code h → g = h := by
  let f : H → α := fun g => g.val x
  let r := Function.invFun f
  have aux (g : H) : ∃ k : off H x, liftAway x k.val = (r (f g)).val⁻¹ * g.val := by
    have e : (r (f g)).val x = g.val x := show f (Function.invFun f (f g)) = f g from Function.apply_invFun_apply
    obtain ⟨k,hk⟩ := away_range (x := x) (g := (r (f g)).val⁻¹ * g.val) (by
      rw [mul_apply,Equiv.Perm.inv_eq_iff_eq]
      exact e.symm)
    have h : k ∈ off H x := by
      change liftAway x k ∈ H
      rw [hk]
      exact H.mul_mem (H.inv_mem (r (f g)).property) g.property
    exact ⟨⟨k,h⟩,hk⟩
  choose c hc using aux
  refine ⟨c,?_⟩
  intro g h e he
  change f g = f h at e
  have eq := hc g
  rw [e,he,hc] at eq
  exact Subtype.ext (mul_left_cancel eq.symm)

lemma count_inside (H : Subgroup (Perm α)) (x : α) {p : α → Prop} [DecidablePred p] :
    card {g : H // p (g.val x)} ≤ card {a // p a} * card (off H x) := by
  obtain ⟨c,hc⟩ := point_code H x
  let f : {g : H // p (g.val x)} → {a // p a} × off H x :=
    fun z => (⟨z.val.val x,z.property⟩,c z.val)
  rw [← Fintype.card_prod]
  refine Fintype.card_le_of_injective f ?_
  intro g h e
  exact Subtype.ext (hc _ _ (congrArg (fun z => z.1.val) e) (congrArg Prod.snd e))

lemma cost_delete {H : Subgroup (Perm α)} {x : α} {p : α → Prop} [DecidablePred p]
    (hp : ∀ g ∈ H, p (g x)) :
    card α * (off H x).index ≤ card {a // p a} * H.index := by
  have h : Nat.card H ≤ card {a // p a} * Nat.card (off H x) := by
    rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
    let f : H → {g : H // p (g.val x)} := fun g => ⟨g,hp _ g.property⟩
    exact (Fintype.card_le_of_injective f (fun _ _ e => congrArg Subtype.val e)).trans
      (count_inside H x)
  have he := Nat.mul_le_mul_left H.index h
  rw [perm_size,mul_left_comm] at he
  apply Nat.le_of_mul_le_mul_right _ (Nat.card_pos (α := off H x))
  rw [mul_assoc,mul_assoc,perm_size,size_away,Nat.mul_factorial_pred]
  · exact he
  exact (Fintype.card_pos_iff.mpr ⟨x⟩).ne'

lemma translate_bad {H : Subgroup (Perm α)} (ht : Trans H) (x y : α)
    {p : α → Prop} [DecidablePred p] (h : ∀ g ∈ H, p (g x) ∨ p (g y)) :
    card H ≤ 2 * card {g : H // p (g.val x)} := by
  obtain ⟨u,hu,e⟩ := ht x y
  let v : H := ⟨u,hu⟩
  let T := {g : H // p (g.val x)}
  have hp (g : H) : ¬ p (g.val x) → p ((g*v).val x) := by
    intro hn
    change p ((g.val * u) x)
    rw [mul_apply,e]
    exact (h _ g.property).resolve_left hn
  let f : H → Bool × T := fun g =>
    if hg : p (g.val x) then (true,⟨g,hg⟩) else (false,⟨g*v,hp g hg⟩)
  have hi : Function.Injective f := by
    intro g k eq
    unfold f at eq
    split at eq <;> split at eq
    · exact congrArg (fun r => r.2.val) eq
    · exact False.elim ((by decide : true ≠ false) (congrArg Prod.fst eq))
    · exact False.elim (Bool.false_ne_true (congrArg Prod.fst eq))
    exact mul_right_cancel (show g*v = k*v from congrArg (fun r => r.2.val) eq)
  simpa only [Fintype.card_prod,Fintype.card_bool] using Fintype.card_le_of_injective f hi

lemma pair_image {H : Subgroup (Perm α)} (ht : Trans H) (x y : α)
    {β : Type} [Fintype β] (e : β ↪ α) (he : card α < 2 * card β) :
    ∃ g ∈ H, ∃ u v : β, g x = e u ∧ g y = e v := by
  by_contra h
  let p := fun z => z ∉ Set.range e
  have hb : ∀ g ∈ H, p (g x) ∨ p (g y) := by
    intro g hg
    by_cases hz : g x ∈ Set.range e
    · obtain ⟨u,hu⟩ := hz
      exact Or.inr (by rintro ⟨v,hv⟩;exact h ⟨g,hg,u,v,hu.symm,hv.symm⟩)
    exact Or.inl hz
  have ha := translate_bad ht x y hb
  have hk := ha.trans (Nat.mul_le_mul_left _ (count_inside H x))
  have hc := card_trans ht x
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at hc
  rw [hc,← mul_assoc] at hk
  have hl := Nat.le_of_mul_le_mul_right hk (Fintype.card_pos (α := off H x))
  have hr : card {z // p z} = card α - card β := by
    rw [card_subtype_compl (fun z => z ∈ Set.range e)]
    rw [Fintype.card_congr (Equiv.ofInjective e e.injective).symm]
  have hle := Fintype.card_le_of_injective e e.injective
  omega

end Gross.Permutation
