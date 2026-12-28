import Gross.CapSum

/-! A unit times a prime power, including modules with torsion. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {R : Type} [Ring R] {p b : ℕ} {u : R}

lemma series_unit (hp : p.Prime) (hb : b+1 < p) (hu : (u-1)^(b+1) = 0)
    (r : ℕ) : ∃ v : R, IsUnit v ∧ series u (p^r) = (p^r) • v := by
  obtain ⟨v,c,hv⟩ := series_factor hp hb hu r
  have hn : IsNilpotent ((u-1)*v) := ⟨b+1,by rw [c.mul_pow,hu,zero_mul]⟩
  exact ⟨_,hn.isUnit_one_add,hv⟩

lemma difference_pow (hu : (u-1)^(b+1) = 0) (n : ℕ) :
    (u^n-1)^(b+1) = 0 := by
  have c : Commute (u-1) (series u n) := (mul_geom_sum u n).trans (geom_sum_mul u n).symm
  rw [show u^n-1 = (u-1) * series u n from (mul_geom_sum u n).symm,c.mul_pow,hu,zero_mul]

lemma series_congruence (hp : p.Prime) (hb : b+1 < p) (hu : (u-1)^(b+1) = 0)
    (r m : ℕ) : ∃ w : R, series (u^(p^r)) (p^m) = (p^m) • (1:R) + p^(r+m) • w := by
  obtain ⟨v,_,hv⟩ := series_unit hp hb hu r
  obtain ⟨w,_,hw⟩ := series_factor hp hb (difference_pow hu (p^r)) m
  have he : u^(p^r)-1 = (u-1)*series u (p^r) := (mul_geom_sum u _).symm
  refine ⟨(u-1)*v*w,?_⟩
  rw [hw,he,hv,mul_smul_comm,smul_mul_assoc,smul_add,smul_smul,pow_add,Nat.mul_comm (p^m)]

variable {A : Type} [AddCommGroup A]

lemma on_mul (f g : AddMonoid.End A) (a : A) : (f*g) a = f (g a) := rfl

lemma on_smul (n : ℕ) (f : AddMonoid.End A) (a : A) : (n • f) a = n • (f a) :=
  AddMonoidHom.nsmul_apply f n a

theorem sum_kernel (hp : p.Prime) (hb : b+1 < p) {f : AddMonoid.End A}
    (hf : (f-1)^(b+1) = 0) (r : ℕ) (a : A) :
    series f (p^r) a = 0 ↔ p^r • a = 0 := by
  obtain ⟨v,hv,he⟩ := series_unit hp hb hf r
  rw [he,on_smul,←map_nsmul]
  refine ⟨fun h => ?_,fun h => by rw [h,map_zero]⟩
  obtain ⟨w,hw⟩ := hv.exists_left_inv
  have ha := DFunLike.congr_fun hw (p^r • a)
  rw [on_mul,h,map_zero,AddMonoid.End.one_apply] at ha
  exact ha.symm

end Gross.Capitulation
