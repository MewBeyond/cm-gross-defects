import Gross.ChoiceDegrees

/-! The CM degree criterion for the first nontrivial thin space. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I G : Type} [Field K] [AddCommGroup G] [Module K G]
    {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable [Fintype I] [FiniteDimensional K G] [∀ i, FiniteDimensional K (E i)]

open Finset

variable (π : (Π i, E i) →ₗ[K] G) (D : Finset I) (e : I → ℕ)

theorem large (hG : finrank K G = D.card)
    (hb : ∀ i, finrank K (E i) = wide D e i)
    (he : ∀ i, 0 < e i) (n : 3 ≤ Fintype.card I)
    (exc : D.card = Fintype.card I → Fintype.card I ≤ 4 →
      Fintype.card I < ∑ j, e j) :
    feasible π 2 := by
  have hi (i) : 0 < finrank K (E i) := by
    rw [hb,wide]
    exact lt_of_lt_of_le (he i) (Nat.le_add_right _ _)
  have hs (i) (h : i ∈ D) : 2 ≤ finrank K (E i) := by
    rw [hb,wide,if_pos h]
    have := he i
    omega
  have hle := card_le_univ D
  by_cases hg : D.card = Fintype.card I
  · have hD : D = univ := eq_of_subset_of_card_le (subset_univ _)
      (by rw [card_univ,hg])
    have h2 (i) := hs i (by rw [hD]; exact mem_univ _)
    by_cases hn : 5 ≤ Fintype.card I
    · exact many_pairs π (by omega) h2 hn
    have h := exc hg (by omega)
    have ha : ∃ a, 2 ≤ e a := by
      by_contra! hz
      have hl := Finset.sum_le_sum (s := univ)
        (show ∀ i ∈ (univ : Finset I), e i ≤ 1 from fun i _ => Nat.le_of_lt_succ (hz i))
      exact h.not_ge (by simpa using hl)
    obtain ⟨a,ha⟩ := ha
    refine extra_degree π (by omega) h2 n a ?_
    rw [hb,wide,if_pos (show a ∈ D by rw [hD]; exact mem_univ _)]
    omega
  by_cases ht : D.card + 1 = Fintype.card I
  · obtain ⟨a,ha⟩ := unique_missing D ht
    exact one_row π (by omega) (by omega) a (hi a) fun i h => hs _ (ha i h)
  exact slack π (by omega) hi

theorem criterion (hG : finrank K G = D.card)
    (hb : ∀ i, finrank K (E i) = wide D e i) (he : ∀ i, 0 < e i)
    (hc : Fintype.card I = 2 → ∀ i, finrank K (E i) ≤ finrank K G → Injective (col π i))
    (exc : 3 ≤ Fintype.card I → D.card = Fintype.card I → Fintype.card I ≤ 4 →
      Fintype.card I < ∑ j, e j) :
    feasible π 2 ↔ 2 ≤ Fintype.card I ∧ ∀ i ∈ D, e i + 2 ≤ ∑ j, e j := by
  by_cases hn : Fintype.card I = 2
  · rw [two_blocks π hn,← degree_test D e he hn]
    constructor
    · intro h
      refine ⟨hn.ge,fun i => ?_⟩
      rw [← hG,← hb]
      exact lt_of_not_ge fun hi => h i (hc hn i hi)
    rintro ⟨_,hw⟩ i hi
    have h := (LinearMap.range (col π i)).finrank_le
    rw [LinearMap.finrank_range_of_inj hi,hb,hG] at h
    exact (hw i).not_ge h
  constructor
  · intro hf
    obtain ⟨h,_⟩ := upper π hf
    refine ⟨h,fun i _ => ?_⟩
    have := largest e he i
    omega
  rintro ⟨h,_⟩
  have n : 3 ≤ Fintype.card I := by omega
  exact large π D e hG hb he n (exc n)

theorem criterion_five (hG : finrank K G = D.card)
    (hb : ∀ i, finrank K (E i) = wide D e i) (he : ∀ i, 0 < e i)
    (hc : Fintype.card I = 2 → ∀ i, finrank K (E i) ≤ finrank K G → Injective (col π i))
    (hd : 5 ≤ ∑ j, e j) :
    feasible π 2 ↔ 2 ≤ Fintype.card I ∧ ∀ i ∈ D, e i + 2 ≤ ∑ j, e j :=
  criterion π D e hG hb he hc (by intros; omega)

end Gross.Choice
