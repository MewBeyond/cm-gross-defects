import Gross.FactorPairs

/-! An index bound for a subgroup that omits every factor, with no
restriction on how it correlates different coordinates. -/

noncomputable section
namespace Gross.Factors

open Subgroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {G : Type} [Group G]

variable [Finite G] {A B C J H : Subgroup G} {n m : ℕ}

lemma mono (J : Subgroup G) (h : A ≤ H) : J.relIndex A ≤ J.relIndex H :=
  relIndex_le_of_le_right h (show J.relIndex H ≠ 0 from
    index_ne_zero_of_finite (H := J.subgroupOf H))

omit [Finite G] in
lemma price (w : Weight A n) (h : ¬ A ≤ J) : n ≤ J.relIndex A := by
  apply w.price (J.subgroupOf A)
  intro e
  apply h
  intro x hx
  have q : (⟨x,hx⟩ : A) ∈ J.subgroupOf A := by rw [e]; exact mem_top _
  exact q

lemma double_price (u : Weight A n) (w : Weight B m) (h : Nat.card A ≤ Nat.card B)
    (ht : J ⊓ B = ⊥) (hb : B ≤ H) : n*m ≤ J.relIndex H := by
  apply le_trans _ (mono J hb)
  rw [← inf_relIndex_right J B,ht,relIndex_bot_left]
  rcases le_total n m with h'|h'
  · exact (Nat.mul_le_mul_right m h').trans w.size
  exact (Nat.mul_le_mul_left n h').trans (u.size.trans h)

variable {ι : Type} {S : ι → Subgroup G} {d : ι → ℕ}

structure Family (S : ι → Subgroup G) (d : ι → ℕ) : Prop where
  weights : ∀ i, Weight (S i) (d i)
  apart : ∀ i j, i ≠ j → Apart (S i) (S j)

open Finset

lemma Family.one_other (w : Family S d) {s : Finset ι} {i b : ι}
    (hm : ∀ j ∈ s, Nat.card (S i) ≤ Nat.card (S j))
    (hn : J ≤ (S i).normalizer)
    (hu : ∀ j ∈ s, ¬ S j ≤ J)
    (hb : b ∈ s.erase i) (h : S b ≤ J ⊔ S i) :
    ∀ j ∈ (s.erase i).erase b, ¬ S j ≤ J ⊔ S i := by
  obtain ⟨e,q⟩ := mem_erase.mp hb
  have hc := w.apart i b e.symm
  have ht := captured (w.weights b) hn hc h (hu b q)
  intro j hj hh
  obtain ⟨r,t⟩ := mem_erase.mp hj
  obtain ⟨a,c⟩ := mem_erase.mp t
  exact no_second ht hn h (hm b q) hc (w.weights j) hh (hu j c)
    (w.apart i j a.symm) (w.apart b j r.symm)

/-- The relative index of J in H bounds the product of the weights of
the commuting factors contained in H but not contained in J. -/
theorem Family.index (w : Family S d) (s : Finset ι)
    (hh : ∀ i ∈ s, S i ≤ H) (hu : ∀ i ∈ s, ¬ S i ≤ J) :
    ∏ i ∈ s, d i ≤ J.relIndex H := by
  induction s using Finset.strongInductionOn generalizing H J with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl|e
    · rw [prod_empty]
      exact Nat.pos_of_ne_zero (show J.relIndex H ≠ 0 from
        index_ne_zero_of_finite (H := J.subgroupOf H))
    obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun j => Nat.card (S j)) e
    let M := H ⊓ (S i).normalizer
    let K := J ⊓ M
    let U := K ⊔ S i
    have hn : K ≤ (S i).normalizer := le_trans inf_le_right inf_le_right
    have he : U ≤ M := sup_le inf_le_right (le_inf (hh i hi) (S i).le_normalizer)
    have hv : ∀ j ∈ s.erase i, S j ≤ M := by
      intro j hj
      obtain ⟨r,h⟩ := mem_erase.mp hj
      exact le_inf (hh j h) (w.apart j i r).norm
    have hk : ∀ j ∈ s, ¬ S j ≤ K :=
      fun j hj le => hu j hj (le_trans le inf_le_left)
    have h' : K.relIndex U * U.relIndex M ≤ J.relIndex H := by
      rw [relIndex_mul_relIndex K U M le_sup_left he]
      change (J ⊓ M).relIndex M ≤ J.relIndex H
      rw [inf_relIndex_right]
      exact mono _ inf_le_left
    apply le_trans _ h'
    rw [← mul_prod_erase s d hi]
    by_cases h : ∃ b ∈ s.erase i, S b ≤ U
    · obtain ⟨b,hb,ha⟩ := h
      obtain ⟨r,t⟩ := mem_erase.mp hb
      have ht := captured (w.weights b) hn (w.apart i b r.symm) ha (hk b t)
      rw [← mul_prod_erase (s.erase i) d hb,← mul_assoc]
      apply Nat.mul_le_mul (double_price (w.weights i) (w.weights b) (hm b t) ht ha)
      exact ih _ ((erase_ssubset hb).trans (erase_ssubset hi))
        (fun j hj => hv j (mem_of_mem_erase hj)) (w.one_other hm hn hk hb ha)
    push_neg at h
    exact Nat.mul_le_mul ((price (w.weights i) (hk i hi)).trans (mono K le_sup_right))
      (ih _ (erase_ssubset hi) hv h)

end Gross.Factors
