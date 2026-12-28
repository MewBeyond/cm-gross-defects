import Gross.FactorWeights
import Mathlib.Data.Nat.Log

/-! Ordered batches and their degree constraints. -/

noncomputable section
namespace Gross.Factors

open Subgroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {G : Type} [Group G]

open Finset
variable {ι : Type} {d : ι → ℕ} {s : Finset ι}

/-- A paid batch removes exactly its set of indices. A bound may be skipped. -/
inductive Batches (d : ι → ℕ) : Finset ι → List ℕ → Prop where
  | empty (ds) : Batches d ∅ ds
  | skip {s b ds} : Batches d s ds → Batches d s (b :: ds)
  | pay {s t b ds} : t ⊆ s → ∏ i ∈ t, d i ≤ b →
      Batches d (s \ t) ds → Batches d s (b :: ds)

lemma Batches.transfer {xs ys : List ℕ} (h : LogTower.Within xs ys)
    (hw : ∀ i, 0 < d i) (p : Batches d s xs) : Batches d s ys := by
  induction h generalizing s with
  | nil => exact p
  | skip _ ih => exact .skip (ih p)
  | free _ ih =>
    cases p with
    | empty => exact .empty _
    | skip h => exact ih h
    | @pay s t b ds h he _ =>
      exact ((Finset.prod_pos fun i (_ : i ∈ t) => hw i).not_ge he).elim
  | pay he _ ih =>
    cases p with
    | empty => exact .empty _
    | skip h => exact .skip (ih h)
    | pay h hd p => exact .pay h (hd.trans he) (ih p)

def room (b : ℕ) (ds : List ℕ) : ℕ := (ds.map (Nat.log b)).sum

theorem uniform (s : Finset ι) (ds : List ℕ) {b : ℕ} (hb : 1 < b) :
    Batches (fun _ => b) s ds ↔ s.card ≤ room b ds := by
  constructor
  · intro p
    induction p with
    | empty => simp
    | skip _ ih =>
      simp only [room,List.map_cons,List.sum_cons] at *
      omega
    | @pay s t a ds ha ht _ ih =>
      rw [prod_const] at ht
      rw [card_sdiff_of_subset ha] at ih
      have h := Nat.le_log_of_pow_le hb ht
      simp only [room,List.map_cons,List.sum_cons] at *
      omega
  induction ds generalizing s with
  | nil =>
    intro e
    have h : s = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e)
    rw [h]
    exact .empty _
  | cons a ds ih =>
    simp only [room,List.map_cons,List.sum_cons] at *
    intro h
    by_cases ha : a = 0
    · subst a
      rw [Nat.log_zero_right,zero_add] at h
      exact .skip (ih _ h)
    obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq
      (show min s.card (Nat.log b a) ≤ s.card from min_le_left _ _)
    refine .pay ht ?_ (ih _ ?_)
    · rw [prod_const,hc]
      exact Nat.pow_le_of_le_log ha (min_le_right _ _)
    rw [card_sdiff_of_subset ht,hc]
    omega

end Gross.Factors
