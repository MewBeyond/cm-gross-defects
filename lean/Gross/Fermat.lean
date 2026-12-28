import Gross.Kernel
import Mathlib.FieldTheory.Finite.Basic

/-! The divisibility statement behind the scaled logarithm tables.
The integer computations deal only with the unit parts. -/

noncomputable section
namespace Gross
namespace Normalized

open PadicInt
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] (L : Normalized p)

lemma power {x : ℚ_[p]} (hx : x ≠ 0) (n : ℕ) : L.value (x^n) = n * L.value x := by
  induction n with
  | zero =>
    have h := L.mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    simpa using (add_left_cancel (h.symm.trans (add_zero _).symm) : L.value 1 = 0)
  | succ n ih =>
    rw [pow_succ,L.mul _ _ (pow_ne_zero _ hx) hx,ih,Nat.cast_succ,add_mul,one_mul]

lemma unit_bound (u : ℤ_[p]) (h : IsUnit u) :
    ‖(u:ℚ_[p])^(p-1) - 1‖ ≤ (p:ℝ)⁻¹ := by
  have hu : toZMod u ≠ 0 := (h.map (toZMod : ℤ_[p] →+* ZMod p)).ne_zero
  have ht : u^(p-1) - 1 ∈ RingHom.ker (toZMod : ℤ_[p] →+* ZMod p) := by
    rw [RingHom.mem_ker,map_sub,map_pow,map_one,ZMod.pow_card_sub_one_eq_one hu,sub_self]
  rw [ker_toZMod,maximalIdeal_eq_span_p] at ht
  have he := (norm_le_pow_iff_mem_span_pow (u^(p-1)-1) 1).mpr (by rwa [pow_one])
  rw [zpow_neg,zpow_natCast,pow_one] at he
  exact he

/-- The two scaled values have the same residue. -/
theorem fermat (h : 3 ≤ p) (u : ℤ_[p]) (hu : IsUnit u) :
    ‖(((p:ℚ_[p])-1)/p) * L.value u - ((u:ℚ_[p])^(p-1)-1)/p‖ < 1 := by
  have hv := L.remainder _ (unit_bound u hu) (Or.inl h)
  rw [add_comm 1,sub_add_cancel,L.power (coe_ne_zero.mpr hu.ne_zero),Nat.cast_sub hp.out.one_le,
    Nat.cast_one] at hv
  rw [div_mul_eq_mul_div,← sub_div,norm_div,div_lt_one (by rw [Padic.norm_p]; positivity)]
  apply lt_of_le_of_lt hv
  rw [Padic.norm_p]
  exact mul_lt_of_lt_one_left (by positivity)
    ((unit_bound u hu).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)))

end Normalized
end Gross
