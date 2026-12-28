import Gross.FewerLetters

/-! Five disjoint pairs amplify a small suborbit to an index exceeding the bound. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

variable {β : Type} [Fintype β] [DecidableEq β]

lemma amplification {H : Subgroup (Perm α)} (ht : Trans H) (ha : card α ≤ 42)
    {x y : α} (hf : Few H x y) {K : Subgroup (Perm β)} {e : β ↪ α}
    (hl : Lifted H K e) (r : ℕ) (hc : 23 + 2*r ≤ card β) :
    8^r ≤ K.index := by
  induction r generalizing β with
  | zero =>
    rw [pow_zero]
    exact Nat.pos_of_ne_zero index_ne_zero_of_finite
  | succ r ih =>
    obtain ⟨g,hg,u,v,hu,hv⟩ := pair_image ht x y e (by omega)
    obtain ⟨a,hh⟩ := transport hf hl g hg u v (by omega) hu hv
    have inductiveBound := ih (keep_away (keep_away hl u) a) (by rw [size_away,size_away];omega)
    have hh' : (off K u).index ≤ K.index := pull_bound K _
    rw [pow_succ']
    exact (Nat.mul_le_mul_left 8 inductiveBound).trans (hh.trans hh')

lemma few_of_not_trans {H : Subgroup (Perm α)} {x : α} (hc : 33 ≤ card α)
    (hi : H.index ≤ 22960) (hn : ¬ Trans (off H x)) :
    ∃ y, Few H x y := by
  have hu : (off H x).index ≤ 22960 := (pull_bound H _).trans hi
  obtain ⟨p,hp,⟨⟨y,hy⟩⟩,hs⟩ := invariant_set (by rw [size_away];omega) hu hn
  let q := fun z : α => ∃ t : {z // z ≠ x}, p t ∧ t.val = z
  have hq : Nat.card {z // q z} ≤ 3 := by
    let f : {z // p z} → {z // q z} := fun a => ⟨a.val.val,a.val,a.property,rfl⟩
    have hf : Function.Surjective f := by
      rintro ⟨z,t,ht,rfl⟩
      exact ⟨⟨t,ht⟩,rfl⟩
    exact (Nat.card_le_card_of_surjective f hf).trans hs
  refine ⟨y.val,y.property.symm,q,hq,?_⟩
  intro h hh e
  obtain ⟨u,eu⟩ := away_range e
  have hu' : u ∈ off H x := by
    change liftAway x u ∈ H
    rw [eu]
    exact hh
  refine ⟨u y,(hp u hu' y).mpr hy,?_⟩
  rw [← eu,liftAway,ofSubtype_apply_of_mem (a := y.val) u y.property]

theorem trans_away {H : Subgroup (Perm α)} (ht : Trans H)
    (hc : 33 ≤ card α) (ha : card α ≤ 42) (hi : H.index ≤ 22960) (x : α) :
    Trans (off H x) := by
  by_contra hn
  obtain ⟨y,hf⟩ := few_of_not_trans hc hi hn
  have hl : Lifted H H (Function.Embedding.refl α) :=
    fun h hh => ⟨h,hh,fun _ => rfl⟩
  have hb := amplification ht ha hf hl 5 hc
  exact (by decide : ¬ (8:ℕ)^5 ≤ 22960) (hb.trans hi)

end Gross.Permutation
