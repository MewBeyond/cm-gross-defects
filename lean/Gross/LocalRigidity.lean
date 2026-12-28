import Gross.LocalDisc

/-! Rigidity from two evaluations. A character is represented by a
function extended by zero at zero. Continuity is only required on
the multiplicative group. -/

noncomputable section
namespace Gross.Local

set_option autoImplicit false
variable {p : ℕ} [hp : Fact p.Prime]

structure Character (f : ℚ_[p] → ℚ_[p]) : Prop where
  zero : f 0 = 0
  add : ∀ x y, x ≠ 0 → y ≠ 0 → f (x*y) = f x + f y
  cont : ∀ x, x ≠ 0 → ContinuousAt f x

namespace Character

variable {f g : ℚ_[p] → ℚ_[p]} (hf : Character f)

include hf

lemma sub (hg : Character g) : Character (f-g) where
  zero := by simp only [Pi.sub_apply,hf.zero,hg.zero,sub_self]
  add x y hx hy := by simp only [Pi.sub_apply,hf.add x y hx hy,hg.add x y hx hy]; ring
  cont x hx := (hf.cont x hx).sub (hg.cont x hx)

lemma one : f 1 = 0 := by
  have h := hf.add 1 1 one_ne_zero one_ne_zero
  rw [one_mul] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

lemma power {x : ℚ_[p]} (hx : x ≠ 0) (n : ℕ) : f (x^n) = (n:ℚ_[p])*f x := by
  induction n with
  | zero => rw [pow_zero,hf.one,Nat.cast_zero,zero_mul]
  | succ n ih => rw [pow_succ,hf.add _ _ (pow_ne_zero n hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

lemma on_disc (h : f (generator p) = 0) {x : ℚ_[p]} (hx : Disc x) : f x = 0 := by
  by_contra hn
  have hd := norm_pos_iff.mpr hn
  obtain ⟨δ,hδ,hc⟩ := Metric.continuousAt_iff.mp (hf.cont x hx.nz) _ hd
  obtain ⟨n,he⟩ := approximate (LogLimit.normalized p) hx hδ
  have ht := hc he
  rw [hf.power (inside p).nz,h,mul_zero,dist_zero_left] at ht
  exact lt_irrefl _ ht

lemma on_units (h : f (generator p) = 0) {x : ℚ_[p]} (hx : ‖x‖ = 1) : f x = 0 := by
  obtain ⟨m,hm,he⟩ := unit_power x hx
  have ha := hf.on_disc h (x := x^m) he
  rw [hf.power (norm_ne_zero_iff.mp (hx.trans_ne one_ne_zero))] at ha
  exact (mul_eq_zero.mp ha).resolve_left (Nat.cast_ne_zero.mpr hm.ne')

lemma on_prime (h : f p = 0) (m : ℤ) : f ((p:ℚ_[p])^m) = 0 := by
  have hn : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  cases m with
  | ofNat n => rw [Int.ofNat_eq_coe,zpow_natCast,hf.power hn,h,mul_zero]
  | negSucc n =>
    have ht := hf.add _ _ (inv_ne_zero (pow_ne_zero (n+1) hn)) (pow_ne_zero (n+1) hn)
    rw [inv_mul_cancel₀ (pow_ne_zero _ hn),hf.one,hf.power hn,h,mul_zero,add_zero] at ht
    rw [zpow_negSucc,ht.symm]

theorem detect (h : f (generator p) = 0) (ht : f p = 0) : f = 0 := by
  funext x
  change f x = 0
  by_cases hx : x = 0
  · rw [hx,hf.zero]
  have hu := LogLimit.norm_stripped hx
  have ha := hf.add _ _ (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))
    (zpow_ne_zero x.valuation (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p:ℚ_[p]) ≠ 0))
  rw [hf.on_units h hu,hf.on_prime ht,add_zero,LogLimit.stripped,
    div_mul_cancel₀ _ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))] at ha
  exact ha

end Character
end Gross.Local
