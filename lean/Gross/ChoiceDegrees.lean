import Gross.ChoicePairs

/-! Local degree inequalities and the role of the largest block. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

open Finset

variable {I : Type} [Fintype I] (D : Finset I) (e : I → ℕ)

def wide (i : I) := e i + if i ∈ D then 1 else 0

lemma largest (h : ∀ i, 0 < e i) (i : I) :
    e i + (Fintype.card I - 1) ≤ ∑ j, e j := by
  let T := Finset.univ.erase i
  have hl : T.card ≤ ∑ j ∈ T, e j := by
    simpa using Finset.sum_le_sum (s := T) (f := fun _ => (1 : ℕ))
      (g := e) (fun j _ => (h j))
  have ht : T.card = Fintype.card I - 1 := by simp [T]
  rw [← Finset.add_sum_erase _ e (mem_univ i),← ht]
  exact Nat.add_le_add_left hl _

lemma sum_wide :
    ∑ j, wide D e j = (∑ j, e j) + D.card := by
  simp [wide,Finset.sum_add_distrib]

lemma opposite (n : Fintype.card I = 2) (i : I) :
    ∃ j, wide D e i + wide D e j = (∑ k, e k) + D.card := by
  have hn : (univ.erase i).card = 1 := by simp [n]
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hn
  use j
  rw [← sum_wide,← Finset.add_sum_erase _ _ (mem_univ i),hj,sum_singleton]

lemma degree_test (h : ∀ i, 0 < e i) (n : Fintype.card I = 2) :
    (∀ i, D.card < wide D e i) ↔ (∀ i ∈ D, e i + 2 ≤ ∑ j, e j) := by
  constructor
  · intro hw i hi
    obtain ⟨j,hj⟩ := opposite D e n i
    rw [show wide D e i = e i + 1 by simp [wide,hi]] at hj
    have := hw j
    omega
  · intro he i
    obtain ⟨j,hj⟩ := opposite D e n i
    by_cases h' : j ∈ D
    · rw [show wide D e j = e j + 1 by simp [wide,h']] at hj
      have := he j h'
      omega
    rw [show wide D e j = e j by simp [wide,h']] at hj
    have := largest e h j
    omega

lemma unique_missing (h : D.card + 1 = Fintype.card I) :
    ∃ a, ∀ i, i ≠ a → i ∈ D := by
  have hn : (univ \ D).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  obtain ⟨j,hj⟩ := Finset.card_eq_one.mp hn
  refine ⟨j,fun i hi => ?_⟩
  by_contra hn'
  have hmem : i ∈ univ \ D := mem_sdiff.mpr ⟨mem_univ _,hn'⟩
  rw [hj,mem_singleton] at hmem
  exact hi hmem

end Gross.Choice
