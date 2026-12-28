import Gross.NormLog
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.SpecificLimits.Normed

/-! A binomial approximation to the local logarithm. The coefficient of
z^(j+1) is expressed through a binomial coefficient with upper index
p^n - 1. The latter is integral and tends to (-1)^j. -/

noncomputable section
namespace Gross.LogLimit

open Filter Finset
open scoped Topology
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime]

def coeff (p : ℕ) [Fact p.Prime] (n j : ℕ) : ℚ_[p] :=
  ↑((p^n-1).choose j)

lemma coeff_le (n j : ℕ) : ‖coeff p n j‖ ≤ 1 := by
  simpa only [Int.cast_natCast,coeff] using
    Padic.norm_int_le_one (p := p) (((p^n-1).choose j : ℕ) : ℤ)

lemma shifted (n j : ℕ) :
    (((p^n).choose (j+1) : ℕ) : ℚ_[p]) = (p:ℚ_[p])^n * coeff p n j / (j+1) := by
  have h : 1 ≤ p^n := Nat.one_le_pow n p hp.out.pos
  have he : (p^n).choose (j+1) * (j+1) = p^n * (p^n-1).choose j := by
    simpa only [Nat.succ_eq_add_one,Nat.sub_add_cancel h] using
      (Nat.succ_mul_choose_eq (p^n-1) j).symm
  have hn : (j:ℚ_[p])+1 ≠ 0 := by rw [← Nat.cast_succ]; exact_mod_cast Nat.succ_ne_zero j
  rw [eq_div_iff hn]
  unfold coeff
  exact_mod_cast he

lemma rec_step (n j : ℕ) :
    coeff p n (j+1) = (p:ℚ_[p])^n * coeff p n j / (j+1) - coeff p n j := by
  rw [← shifted,Nat.choose_succ_right _ _ (pow_pos hp.out.pos n),Nat.cast_add]
  unfold coeff
  rw [add_sub_cancel_left]

lemma to_zero (p : ℕ) [Fact p.Prime] :
    Tendsto (fun n : ℕ => (p:ℚ_[p])^n) atTop (𝓝 0) := by
  apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
  rw [Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt)

lemma limit (p : ℕ) [Fact p.Prime] (j : ℕ) :
    Tendsto (fun n => coeff p n j) atTop (𝓝 ((-1:ℚ_[p])^j)) := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    have h := (((to_zero p).mul ih).div_const ((j:ℚ_[p])+1)).sub ih
    simpa only [rec_step,zero_mul,zero_div,zero_sub,pow_succ,mul_neg_one] using h

def term (z c : ℚ_[p]) (j : ℕ) := c * z^(j+1) / ((j:ℚ_[p])+1)

def difference (x : ℚ_[p]) (n : ℕ) :=
  (x^(p^n)-1) / (p:ℚ_[p])^n

lemma expansion (z : ℚ_[p]) (n : ℕ) :
    HasSum (fun j => term z (coeff p n j) j) (difference (1+z) n) := by
  have eq : difference (1+z) n = ∑ j ∈ range (p^n), term z (coeff p n j) j := by
    rw [difference,add_comm 1 z,add_pow,Finset.sum_range_succ']
    simp only [pow_zero,one_pow,mul_one,Nat.choose_zero_right,Nat.cast_one,
      add_sub_cancel_right]
    rw [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← div_eq_mul_inv,shifted,term]
    have hn : (p:ℚ_[p])^n ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    rw [mul_div_assoc',mul_left_comm _ ((p:ℚ_[p])^n),div_right_comm,mul_div_cancel_left₀ _ hn,
      mul_comm]
  rw [eq]
  apply hasSum_sum_of_ne_finset_zero
  intro j hj
  have h : p^n-1 < j := by
    have ht := pow_pos hp.out.pos n
    rw [Finset.mem_range] at hj
    omega
  simp [term,coeff,Nat.choose_eq_zero_of_lt h]

end Gross.LogLimit
