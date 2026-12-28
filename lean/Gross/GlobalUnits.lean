import Gross.PrincipalSpace

/-! The principal equations are equivalent to testing every p-unit,
including nonintegral ones, with the actual integer valuations. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue PadicInt
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {d : Table} (h : CheckedRoots p d)

def valAt (x : FieldK) (i : Label) : ℤ := (embedding h i x).valuation

lemma ord_value {x : FieldK} {v : Label → ℕ} (ho : Orders h x v) (i : Label) :
    valAt h x i = (v i:ℤ) := by
  obtain ⟨u,hu,he⟩ := ho i
  have hp0 : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn : (u:ℚ_[p]) ≠ 0 := PadicInt.coe_ne_zero.mpr hu.ne_zero
  have hm : ‖(u:ℚ_[p])‖ = 1 := PadicInt.isUnit_iff.mp hu
  rw [Padic.norm_eq_zpow_neg_valuation hn,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast hp.out.ne_one),neg_eq_zero] at hm
  rw [valAt,he,Padic.valuation_mul (pow_ne_zero _ hp0) hn,Padic.valuation_pow,Padic.valuation_p,
    mul_one,hm,add_zero]

lemma has_orders {x : FieldK} (hx : x ≠ 0) (hn : ∀ i, 0 ≤ valAt h x i) :
    ∃ v : Label → ℕ, Orders h x v := by
  refine ⟨fun i => (valAt h x i).toNat,?_⟩
  intro i
  let t := embedding h i x
  have ht : t ≠ 0 := (map_ne_zero_iff _ (embedding h i).injective).mpr hx
  let u := mkUnits (LogLimit.norm_stripped ht)
  refine ⟨u,u.isUnit,?_⟩
  change t = (p:ℚ_[p])^(valAt h x i).toNat * LogLimit.stripped t
  rw [← zpow_natCast,Int.toNat_of_nonneg (hn i),LogLimit.stripped]
  exact (mul_div_cancel₀ _ (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))).symm

lemma shift_order {x : FieldK} (hx : x ≠ 0) (n : ℕ) (i : Label) :
    valAt h ((p:FieldK)^n*x) i = (n:ℤ) + valAt h x i := by
  have hp0 : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hn : embedding h i x ≠ 0 := (map_ne_zero_iff _ (embedding h i).injective).mpr hx
  rw [valAt,map_mul,map_pow,map_natCast,Padic.valuation_mul (pow_ne_zero _ hp0) hn,Padic.valuation_pow,
    Padic.valuation_p,mul_one]
  rfl

lemma clear_prime {x : FieldK} (e : Away p x) :
    ∃ (n : ℕ) (v : Label → ℕ), Supported p ((p:FieldK)^n*x) ∧ Orders h ((p:FieldK)^n*x) v := by
  obtain ⟨a,ha⟩ := e.num
  obtain ⟨b,hb⟩ := e.den
  let t := Finset.univ.sup fun i => (-valAt h x i).toNat
  let n := a+t
  have hn : (p:FieldK)^n*x ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)) e.nz
  have hp' : IsIntegral ℤ (p:FieldK) := by
    simpa using (isIntegral_algebraMap (R := ℤ) (A := FieldK) (x := (p:ℤ)))
  have hm : IsIntegral ℤ ((p:FieldK)^n*x) := by
    rw [show n = t+a from Nat.add_comm _ _,pow_add,mul_assoc]
    exact (hp'.pow t).mul ha
  have hu (i) : 0 ≤ valAt h ((p:FieldK)^n*x) i := by
    rw [shift_order h e.nz]
    have hi : (-valAt h x i).toNat ≤ t := Finset.le_sup (f := fun i => (-valAt h x i).toNat)
      (Finset.mem_univ i)
    omega
  obtain ⟨v,hv⟩ := has_orders h hn hu
  refine ⟨n,v,⟨hm,n+b,_,hb,?_⟩,hv⟩
  rw [mul_mul_mul_comm,mul_inv_cancel₀ e.nz,mul_one,← pow_add]

end Gross.OcticField
