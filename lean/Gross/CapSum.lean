import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Group.Subgroup.Basic

/-! Divisibility of the sum of powers of a unipotent operator. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {p b n : ℕ}

lemma binom_dvd (hp : p.Prime) {j : ℕ} (hj : j+1 < p) (r : ℕ) :
    p^r ∣ (p^r).choose (j+1) := by
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt
    (Nat.succ_pos j) hj)).pow_left r
  apply hc.dvd_of_dvd_mul_right
  generalize hn : p^r = n
  have h : 0 < n := hn ▸ pow_pos hp.pos r
  cases n with
  | zero => omega
  | succ n =>
    rw [← Nat.succ_mul_choose_eq]
    exact dvd_mul_right _ _

variable {R : Type} [Ring R]

def series (u : R) (n : ℕ) := ∑ i ∈ range n, u^i

lemma expanded (v : R) (n : ℕ) :
    series (v+1) n = ∑ i ∈ range n, v^i * ↑(n.choose (i+1)) := by
  induction n with
  | zero => simp [series]
  | succ n ih =>
    have h : series (v+1) (n+1) = series (v+1) n + (v+1)^n := sum_range_succ _ _
    have e : ∑ i ∈ range (n+1), v^i * ↑(n.choose (i+1)) =
        ∑ i ∈ range n, v^i * ↑(n.choose (i+1)) := by
      rw [sum_range_succ,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
          Nat.cast_zero,mul_zero,add_zero]
    rw [h,ih,(Commute.one_right v).add_pow n]
    simp only [one_pow,mul_one,Nat.choose_succ_succ,Nat.cast_add,mul_add,sum_add_distrib,e]
    exact add_comm _ _

lemma short_series {u : R} (hu : (u-1)^b = 0) (n : ℕ) :
    series u n = ∑ i ∈ range b, (u-1)^i * ↑(n.choose (i+1)) := by
  have e := expanded (u-1) n
  rw [sub_add_cancel] at e
  rw [e]
  rcases le_total n b with h|h
  · apply sum_subset (range_mono h)
    intro i _ hi
    have hl : n < i+1 := by simp only [mem_range,not_lt] at hi; omega
    rw [Nat.choose_eq_zero_of_lt hl,Nat.cast_zero,mul_zero]
  symm
  apply sum_subset (range_mono h)
  intro i _ hi
  rw [pow_eq_zero_of_le (not_lt.mp (mt mem_range.mpr hi)) hu,zero_mul]

lemma series_factor (hp : p.Prime) (hb : b+1 < p) {u : R}
    (hu : (u-1)^(b+1) = 0) (r : ℕ) :
    ∃ v : R, Commute (u-1) v ∧ series u (p^r) = (p^r) • (1+(u-1)*v) := by
  let a (i : ℕ) := (p^r).choose (i+2) / p^r
  let v := ∑ i ∈ range b, (u-1)^i * ↑(a i)
  have c : Commute (u-1) v := by
    apply Commute.sum_right
    intro i _
    exact ((Commute.refl _).pow_right i).mul_right (Nat.cast_commute _ _).symm
  refine ⟨v,c,?_⟩
  rw [short_series hu,sum_range_succ',Nat.choose_one_right,pow_zero,one_mul,smul_add,
      Nat.smul_one_eq_cast,add_comm]
  congr 1
  unfold v
  rw [mul_sum,nsmul_eq_mul,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have hd : p^r ∣ (p^r).choose (i+2) :=
    binom_dvd hp (j := i+1) (by have := mem_range.mp hi; omega) r
  have he : (p^r).choose (i+2) = a i * p^r := (Nat.div_mul_cancel hd).symm
  rw [he,Nat.cast_mul,← mul_assoc,Nat.cast_comm (p^r),← mul_assoc (u-1),← pow_succ']

end Gross.Capitulation
