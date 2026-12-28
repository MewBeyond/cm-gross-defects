import Gross.LogSeries
import Gross.Fermat

/-! Construction of the normalized local logarithm at every prime.
The factor p-1 is taken after removing the valuation. -/

noncomputable section
namespace Gross.LogLimit

open Filter
open scoped Topology
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {x y u v : ℚ_[p]}

lemma power_one (h : Tendsto (difference y) atTop (𝓝 v)) :
    Tendsto (fun n : ℕ => y^(p^n)) atTop (𝓝 1) := by
  have h' := (h.mul (to_zero p)).add_const (1:ℚ_[p])
  have he (n : ℕ) : difference y n * (p:ℚ_[p])^n + 1 = y^(p^n) := by
    rw [difference,div_mul_cancel₀ _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)),
      sub_add_cancel]
  simpa only [he,mul_zero,zero_add] using h'

lemma mul_limit (hx : Tendsto (difference x) atTop (𝓝 u))
    (hy : Tendsto (difference y) atTop (𝓝 v)) :
    Tendsto (difference (x*y)) atTop (𝓝 (u+v)) := by
  have he : difference (x*y) = fun n => difference x n * y^(p^n) + difference y n := by
    funext n
    rw [difference,difference,difference,mul_pow,← mul_div_right_comm,← add_div]
    congr 1
    ring
  rw [he]
  simpa only [mul_one] using (hx.mul (power_one hy)).add hy

lemma pow_limit (hx : Tendsto (difference x) atTop (𝓝 u)) (m : ℕ) :
    Tendsto (difference (x^m)) atTop (𝓝 (m*u)) := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,zero_mul]
    have he : difference (1:ℚ_[p]) = fun _ => 0 := by funext n; simp [difference]
    rw [he]
    exact tendsto_const_nhds
  | succ m ih =>
    rw [pow_succ,Nat.cast_succ,add_mul,one_mul]
    exact mul_limit ih hx

def stripped (x : ℚ_[p]) := x / (p:ℚ_[p])^x.valuation

def unitPower (x : ℚ_[p]) := (stripped x)^(p-1)

lemma norm_stripped (hx : x ≠ 0) : ‖stripped x‖ = 1 := by
  have h0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [stripped,norm_div,norm_zpow,Padic.norm_p,Padic.norm_eq_zpow_neg_valuation hx,
    inv_zpow,← zpow_neg,div_self (zpow_ne_zero _ h0)]

lemma near (hx : x ≠ 0) : ‖unitPower x - 1‖ < 1 :=
  (Normalized.unit_bound _ (PadicInt.mkUnits (norm_stripped hx)).isUnit).trans_lt
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt))

lemma stripped_mul (hx : x ≠ 0) (hy : y ≠ 0) :
    stripped (x*y) = stripped x * stripped y := by
  have hp0 : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [stripped,stripped,stripped,Padic.valuation_mul hx hy,zpow_add₀ hp0,div_mul_div_comm]

lemma on_unit (hx : ‖x‖ = 1) : stripped x = x := by
  have h0 : x ≠ 0 := norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero)
  have h1 : (p:ℝ) ≠ 1 := by exact_mod_cast hp.out.ne_one
  rw [Padic.norm_eq_zpow_neg_valuation h0,zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) h1,
    neg_eq_zero] at hx
  rw [stripped,hx,zpow_zero,div_one]

def raw (x : ℚ_[p]) := series (unitPower x - 1)

def value (x : ℚ_[p]) := raw x / ((p-1:ℕ):ℚ_[p])

lemma raw_limit (hx : x ≠ 0) : Tendsto (difference (unitPower x)) atTop (𝓝 (raw x)) := by
  have h := tendsto_series _ (near hx)
  rwa [add_comm 1,sub_add_cancel] at h

lemma product (hx : x ≠ 0) (hy : y ≠ 0) : value (x*y) = value x + value y := by
  have hm : unitPower (x*y) = unitPower x * unitPower y := by
    rw [unitPower,stripped_mul hx hy,mul_pow]
    rfl
  have h := raw_limit (mul_ne_zero hx hy)
  rw [hm] at h
  have he := tendsto_nhds_unique h (mul_limit (raw_limit hx) (raw_limit hy))
  rw [value,value,value,he,add_div]

lemma prime_zero (p : ℕ) [hp : Fact p.Prime] : value (p:ℚ_[p]) = 0 := by
  have h := raw_limit (x := (p:ℚ_[p])) (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  have he : unitPower (p:ℚ_[p]) = 1 := by
    rw [unitPower,stripped,Padic.valuation_p,zpow_one,div_self (Nat.cast_ne_zero.mpr hp.out.ne_zero),
      one_pow]
  rw [he] at h
  have hf : difference (1:ℚ_[p]) = fun _ => 0 := by funext n; simp [difference]
  rw [hf] at h
  rw [value,tendsto_nhds_unique h tendsto_const_nhds,zero_div]

lemma at_one (z : ℚ_[p]) (hz : ‖z‖ < 1) : value (1+z) = series z := by
  have hu : ‖1+z‖ = 1 := by
    have he : ‖(1+z)-1‖ < ‖(1:ℚ_[p])‖ := by simpa
    exact (Padic.norm_eq_of_norm_sub_lt_right he).trans norm_one
  have hn : 1+z ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
  have h := raw_limit hn
  rw [unitPower,on_unit hu] at h
  have he := tendsto_nhds_unique h (pow_limit (tendsto_series z hz) (p-1))
  have hm : ((p-1:ℕ):ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp.out.one_lt; omega)
  rw [value,he,mul_div_cancel_left₀ _ hm]

def normalized (p : ℕ) [Fact p.Prime] : Normalized p where
  value := value
  mul _ _ := product
  at_p := prime_zero p
  series z hz := by rw [at_one z hz]; exact summed z hz

end Gross.LogLimit
