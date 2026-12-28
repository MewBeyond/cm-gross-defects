import Gross.Padic
import Mathlib.Tactic.Positivity

/-! Bounding the nonlinear part of the logarithm with the normalization
used in the article. The smaller ball also works at the prime two. -/

noncomputable section
namespace Gross
namespace Normalized

open Filter Finset
open scoped Topology
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime]

lemma denom (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : n ≠ 0) :
    ‖(n : ℚ_[p])‖⁻¹ ≤ (n : ℝ) := by
  have he : 0 < n := Nat.pos_of_ne_zero hn
  rw [Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hn),
    Padic.valuation_natCast,zpow_neg,inv_inv,zpow_natCast]
  exact_mod_cast Nat.le_of_dvd he (pow_padicValNat_dvd (p := p))

lemma decay {r : ℝ} (hr : 0 ≤ r) (h : 3*r ≤ 1) (n : ℕ) :
    r^(n+1) * ((n:ℝ)+3) ≤ 1 := by
  induction n with
  | zero => simpa [mul_comm] using h
  | succ n ih =>
    rw [pow_succ,mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hr _)) ih
    push_cast
    nlinarith [show 0 ≤ (n:ℝ) from Nat.cast_nonneg n]

lemma bound {r : ℝ} (hr : 0 ≤ r) (h : r ≤ (p:ℝ)⁻¹)
    (hd : 3 ≤ p ∨ r ≤ (p:ℝ)⁻¹ ^ 2) (n : ℕ) :
    r^(n+1) * ‖((n+2:ℕ) : ℚ_[p])‖⁻¹ ≤ (p:ℝ)⁻¹ := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  have hp0 : (0:ℝ) < p := by linarith
  have hc : (p:ℝ)⁻¹ ≤ 1/2 := by
    rw [one_div]
    exact (inv_le_inv₀ hp0 (by norm_num)).mpr hp'
  cases n with
  | zero =>
    rw [pow_one]
    rcases hd with hd|hd
    · have he : p.Coprime 2 := hp.out.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide) hd)
      rw [Padic.norm_natCast_eq_one_iff.mpr he,inv_one,mul_one]
      exact h
    · have he := denom p 2 (by decide)
      push_cast at he
      have hk := mul_le_mul_of_nonneg_left hc (inv_nonneg.mpr hp0.le)
      change r * ‖((2:ℕ) : ℚ_[p])‖⁻¹ ≤ _
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left he hr]
  | succ n =>
    have ht : 3*r ≤ 1 := by
      rcases hd with hd|hd
      · have ht : (3:ℝ) ≤ p := by exact_mod_cast hd
        exact le_trans (mul_le_mul_of_nonneg_left h (by norm_num))
          ((mul_le_mul_of_nonneg_right ht (inv_nonneg.mpr hp0.le)).trans_eq
            (mul_inv_cancel₀ hp0.ne'))
      · nlinarith [inv_nonneg.mpr hp0.le]
    rw [pow_succ',mul_assoc]
    have hden := denom p (n+1+2) (by omega)
    have he : ‖((n+1+2:ℕ) : ℚ_[p])‖⁻¹ ≤ (n:ℝ)+3 := by
      refine le_trans hden ?_
      push_cast
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left he (pow_nonneg hr _)).trans (decay hr ht n)) hr)
      (by simpa using h)

lemma norm_sum {f : ℕ → ℚ_[p]} {a : ℚ_[p]} (h : HasSum f a)
    (r : ℝ) (hr : 0 ≤ r) (hf : ∀ n, ‖f n‖ ≤ r) : ‖a‖ ≤ r := by
  refine le_of_tendsto h.norm (Eventually.of_forall ?_)
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact (Padic.nonarchimedean _ _).trans (max_le (hf i) ih)

variable (L : Normalized p)

theorem remainder (z : ℚ_[p]) (hz : ‖z‖ ≤ (p:ℝ)⁻¹)
    (he : 3 ≤ p ∨ ‖z‖ ≤ (p:ℝ)⁻¹ ^ 2) :
    ‖L.value (1+z) - z‖ ≤ ‖z‖ * (p:ℝ)⁻¹ := by
  have lt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have h := (hasSum_nat_add_iff' 1).mpr (L.series z (hz.trans_lt lt))
  simp only [Finset.sum_range_one,pow_zero,Nat.cast_zero,zero_add,pow_one,one_mul,div_one] at h
  refine norm_sum h _ (by positivity) ?_
  intro n
  rw [norm_div,norm_mul,norm_pow,norm_pow,norm_neg,norm_one,one_pow,one_mul,
    div_eq_mul_inv,pow_succ',mul_assoc,← Nat.cast_add_one]
  exact mul_le_mul_of_nonneg_left (bound (norm_nonneg z) hz he n) (norm_nonneg z)

theorem small_kernel (z : ℚ_[p]) (hz : ‖z‖ ≤ (p:ℝ)⁻¹ ^ 2)
    (h : L.value (1+z) = 0) : z = 0 := by
  have lt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hm : ‖z‖ ≤ (p:ℝ)⁻¹ := hz.trans (by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) lt.le)
  have he := L.remainder z hm (Or.inr hz)
  rw [h,zero_sub,norm_neg] at he
  by_contra hn
  exact (mul_lt_of_lt_one_right (norm_pos_iff.mpr hn) lt).not_ge he

end Normalized
end Gross
