import Gross.CanonicalLog

/-! The branch is unique on the multiplicative group. For every prime
it is continuous at each nonzero element. -/

noncomputable section
namespace Gross.Normalized

open LogLimit
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] (L : Normalized p)

@[simp] lemma log_one : L.value 1 = 0 := by
  simpa using (L.power (x := 1) one_ne_zero 0)

lemma quotient (x y : ℚ_[p]) (hx : x ≠ 0) (hy : y ≠ 0) :
    L.value (x/y) = L.value x - L.value y := by
  rw [eq_sub_iff_add_eq,← L.mul _ _ (div_ne_zero hx hy) hy,div_mul_cancel₀ _ hy]

lemma on_powers (m : ℤ) : L.value ((p:ℚ_[p])^m) = 0 := by
  have hn : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  cases m with
  | ofNat n => rw [Int.ofNat_eq_coe,zpow_natCast,L.power hn,L.at_p,mul_zero]
  | negSucc n =>
    rw [zpow_negSucc,← one_div,L.quotient _ _ one_ne_zero (pow_ne_zero _ hn),L.log_one,
      L.power hn,L.at_p,mul_zero,sub_zero]

theorem unique_value (x : ℚ_[p]) (hx : x ≠ 0) :
    L.value x = (normalized p).value x := by
  have hp0 : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he := L.series _ (near hx)
  rw [add_comm 1,sub_add_cancel] at he
  have hm : L.value (unitPower x) = raw x := he.unique (summed _ (near hx))
  have hn : stripped x ≠ 0 := div_ne_zero hx (zpow_ne_zero _ hp0)
  rw [unitPower,L.power hn,stripped,L.quotient _ _ hx (zpow_ne_zero _ hp0),
    L.on_powers,sub_zero] at hm
  change L.value x = raw x / ((p-1:ℕ):ℚ_[p])
  rw [← hm,mul_div_cancel_left₀]
  exact Nat.cast_ne_zero.mpr (by have := hp.out.one_lt; omega)

lemma norm_local (z : ℚ_[p]) (hz : ‖z‖ ≤ (p:ℝ)⁻¹^2) :
    ‖L.value (1+z)‖ ≤ ‖z‖ := by
  have lt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hm : ‖z‖ ≤ (p:ℝ)⁻¹ := hz.trans (by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) lt.le)
  have he := (L.remainder _ hm (Or.inr hz)).trans (mul_le_of_le_one_right (norm_nonneg z) lt.le)
  have ht := (Padic.nonarchimedean (L.value (1+z) - z) z).trans (max_le he le_rfl)
  rwa [sub_add_cancel] at ht

theorem continuous_nonzero (x : ℚ_[p]) (hx : x ≠ 0) : ContinuousAt L.value x := by
  rw [Metric.continuousAt_iff]
  intro ε he
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  refine ⟨min ((p:ℝ)⁻¹^2) ε * ‖x‖,by positivity,?_⟩
  intro y hy
  rw [dist_eq_norm] at hy ⊢
  let z := (y-x)/x
  have hz : ‖z‖ < min ((p:ℝ)⁻¹^2) ε := by
    rw [show z = (y-x)/x from rfl,norm_div]
    exact (div_lt_iff₀ hx0).mpr hy
  have hm := lt_min_iff.mp hz
  have hn : ‖z‖ < 1 := by
    have hl : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
    exact hm.1.trans (pow_lt_one₀ (by positivity) hl (by decide))
  have hh : 1+z ≠ 0 := by
    intro h
    have : z = -1 := eq_neg_of_add_eq_zero_left ((add_comm z 1).trans h)
    simp [this] at hn
  have ha : (1+z)*x = y := by
    rw [add_mul,one_mul,show z = (y-x)/x from rfl,div_mul_cancel₀ _ hx,add_comm,sub_add_cancel]
  have hb := L.mul _ _ hh hx
  rw [ha] at hb
  rw [hb,add_sub_cancel_right]
  exact (L.norm_local _ hm.1.le).trans_lt hm.2

end Gross.Normalized
