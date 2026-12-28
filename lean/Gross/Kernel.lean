import Gross.NormLog
import Mathlib.NumberTheory.Padics.RingHoms

/-! The logarithm kernel used for the signed tests follows from the
series, using reduction modulo the square of the prime even at two. -/

noncomputable section
namespace Gross

open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime]

lemma unit_power (x : ℚ_[p]) (h : ‖x‖ = 1) :
    ∃ m : ℕ, 0 < m ∧ ‖x^m - 1‖ ≤ (p:ℝ)⁻¹ ^ 2 := by
  let u := PadicInt.mkUnits h
  let f : ℤ_[p] →+* ZMod (p^2) := PadicInt.toZModPow 2
  let g := Units.map f.toMonoidHom u
  let m := Nat.card (ZMod (p^2))ˣ
  have hr : f ((u : ℤ_[p])^m - 1) = 0 := by
    rw [map_sub,map_one,map_pow,sub_eq_zero]
    exact congrArg Units.val (show g^m = 1 from pow_card_eq_one')
  have hs : ‖(u : ℤ_[p])^m - 1‖ ≤ (p : ℝ)^(-(2:ℕ) : ℤ) := by
    rw [PadicInt.norm_le_pow_iff_mem_span_pow,← PadicInt.ker_toZModPow,RingHom.mem_ker]
    exact hr
  rw [zpow_neg,zpow_natCast,← inv_pow] at hs
  exact ⟨m,Nat.card_pos,hs⟩

variable {E : Type} [Field E] [NumberField E] (L : Normalized p)
  (e : E →ₐ[ℚ] ℚ_[p])

lemma local_prime : localValue e (rationalPrime p E) = p := by
  change e (p:E) = _
  exact map_natCast e _

lemma local_smul (u : Multiples E) (a : ℤ) :
    localValue e (a • u) = localValue e u ^ a := by
  rw [localValue,localValue,toMul_zsmul,Units.val_zpow_eq_zpow_val,map_zpow₀]

lemma local_sub (u v : Multiples E) :
    localValue e (u-v) = localValue e u / localValue e v := by
  rw [localValue,localValue,localValue,toMul_sub,Units.val_div_eq_div_val,map_div₀]

lemma local_one {u : Multiples E} (h : localValue e u = 1) : u = 0 := by
  apply Additive.toMul.injective
  apply Units.ext
  apply e.injective
  change localValue e u = e 1
  rw [h,map_one]

theorem kernel : PowerKernel (rationalPrime p E) (fieldLog L e) := by
  intro u hu
  let k := (localValue e u).valuation
  let P := rationalPrime p E
  let w := u-k • P
  have hz : fieldLog L e P = 0 := by
    change L.value (localValue e (rationalPrime p E)) = 0
    rw [local_prime,L.at_p]
  have hw : fieldLog L e w = 0 := by
    rw [show w = u-k • P from rfl,map_sub,map_zsmul,hu,hz,smul_zero,sub_self]
  have hnorm : ‖localValue e w‖ = 1 := by
    have hp0 : (p:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    unfold w P
    rw [local_sub,local_smul,local_prime,norm_div,norm_zpow,Padic.norm_p,
      Padic.norm_eq_zpow_neg_valuation (local_ne e u),inv_zpow,← zpow_neg]
    exact div_self (zpow_ne_zero _ hp0)
  obtain ⟨m,hm,he⟩ := unit_power _ hnorm
  have hv : (m:ℤ) • w = 0 := by
    apply local_one e
    have hv := map_zsmul (fieldLog L e) (m:ℤ) w
    rw [hw,smul_zero] at hv
    change L.value (localValue e ((m:ℤ) • w)) = 0 at hv
    rw [local_smul,zpow_natCast] at hv ⊢
    exact sub_eq_zero.mp (L.small_kernel _ he (by rwa [add_comm,sub_add_cancel]))
  rw [show w = u-k • P from rfl,zsmul_sub,← mul_zsmul,sub_eq_zero] at hv
  exact ⟨m,(m:ℤ)*k,Int.ofNat_ne_zero.mpr hm.ne',hv⟩

end Gross
