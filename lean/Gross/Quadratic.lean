import Gross.Four

/-! Converting the four-place test to a single square class. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


structure Binary (K : Type*) where
  a : K
  b : K
  c : K
  d : K

namespace Binary
variable {K : Type*} [Field K] (B : Binary K)

def linear : K × K →ₗ[K] K × K :=
  ((B.a • LinearMap.fst K K K) + (B.b • LinearMap.snd K K K)).prod
    ((B.c • LinearMap.fst K K K) + (B.d • LinearMap.snd K K K))

def disc := (B.a-B.d)^2+4*B.b*B.c
def eqn (z : K) := B.b*z^2+(B.a-B.d)*z-B.c
def valAt (z : K) := B.a+B.b*z
def root (z : K) := 2*B.b*z+(B.a-B.d)
def slope (w : K) := (w-(B.a-B.d))/(2*B.b)

theorem linear_apply (u : K × K) :
    B.linear u = (B.a*u.1+B.b*u.2,B.c*u.1+B.d*u.2) := rfl

theorem eigenpair (z l : K) : B.linear (1,z) = l • (1,z) ↔
    B.eqn z = 0 ∧ l = B.valAt z := by
  simp only [linear_apply,Prod.smul_mk,smul_eq_mul,mul_one,Prod.mk.injEq]
  unfold eqn valAt
  constructor
  · rintro ⟨h,he⟩
    subst l
    exact ⟨by linear_combination -he,rfl⟩
  · rintro ⟨h,rfl⟩
    exact ⟨rfl,by linear_combination -h⟩

lemma normalize (hb : B.b ≠ 0) {u : K × K} (hu : u ≠ 0) {l : K}
    (he : B.linear u = l • u) :
    ∃ z : K, u.1 ≠ 0 ∧ u = u.1 • (1,z) ∧ B.eqn z = 0 ∧ l = B.valAt z := by
  have hn : u.1 ≠ 0 := by
    intro hz
    have hi : B.a*u.1 + B.b*u.2 = l*u.1 := congrArg Prod.fst he
    rw [hz,mul_zero,zero_add,mul_zero] at hi
    exact hu (Prod.ext hz ((mul_eq_zero.mp hi).resolve_left hb))
  let z := u.2 / u.1
  have h : u = u.1 • (1,z) :=
    Prod.ext (mul_one _).symm (mul_div_cancel₀ _ hn).symm
  refine ⟨z,hn,h,(B.eigenpair z l).mp ?_⟩
  apply smul_right_injective _ hn
  dsimp only
  rw [← map_smul,← h,he,smul_comm _ l,← h]

theorem parametric (hb : B.b ≠ 0) (u v : K × K) :
    OnEigenline B.linear u v ↔ ∃ z t : K, B.eqn z = 0 ∧ u.1 ≠ 0 ∧
      u = u.1 • (1,z) ∧ v = t • u ∧ Admissible (B.valAt z) t := by
  constructor
  · rintro ⟨hu,l,t,hl,rfl,ht⟩
    obtain ⟨z,hn,hz,hq,he⟩ := B.normalize hb hu hl
    exact ⟨z,t,hq,hn,hz,rfl,he ▸ ht⟩
  · rintro ⟨z,t,hq,hn,hz,he,ht⟩
    refine ⟨fun h => hn (congrArg Prod.fst h),B.valAt z,t,?_,he,ht⟩
    have e := (B.eigenpair z (B.valAt z)).mpr ⟨hq,rfl⟩
    calc
      B.linear u = B.linear (u.1 • (1,z)) := congrArg B.linear hz
      _ = B.valAt z • u := by rw [map_smul,e,smul_comm,← hz]

variable [CharZero K]

lemma square_iff (hb : B.b ≠ 0) (z : K) : (B.root z)^2 = B.disc ↔ B.eqn z = 0 := by
  have h : (B.root z)^2 - B.disc = 4*B.b*B.eqn z := by
    unfold root disc eqn
    ring
  rw [← sub_eq_zero,h,mul_eq_zero]
  exact or_iff_right (mul_ne_zero (by norm_num) hb)

lemma root_slope (hb : B.b ≠ 0) (w : K) : B.root (B.slope w) = w := by
  rw [root,slope,mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hb),sub_add_cancel]

lemma slope_root (hb : B.b ≠ 0) (z : K) : B.slope (B.root z) = z := by
  rw [slope,root,add_sub_cancel_right, mul_div_cancel_left₀ _ (mul_ne_zero two_ne_zero hb)]

def rootEquiv (hb : B.b ≠ 0) :
    {z // B.eqn z = 0} ≃ {w // w^2 = B.disc} where
  toFun z := ⟨B.root z,(B.square_iff hb z).mpr z.2⟩
  invFun w := ⟨B.slope w,(B.square_iff hb _).mp (by rw [B.root_slope hb,w.2])⟩
  left_inv z := Subtype.ext (B.slope_root hb z)
  right_inv w := Subtype.ext (B.root_slope hb w)

theorem two_lines (hb : B.b ≠ 0) (hd : B.disc ≠ 0) {w : K} (hw : w^2 = B.disc) :
    B.slope w ≠ B.slope (-w) ∧
    ∀ z : K, B.eqn z = 0 ↔ z = B.slope w ∨ z = B.slope (-w) := by
  have hi : Function.Injective B.slope := Function.LeftInverse.injective (B.root_slope hb)
  have hn : w ≠ 0 := by
    intro he
    exact hd (hw.symm.trans (by rw [he,zero_pow (by decide : 2 ≠ 0)]))
  constructor
  · intro h
    have he := hi h
    exact mul_ne_zero (show (2:K) ≠ 0 from two_ne_zero) hn (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr he)
  · intro z
    rw [← B.square_iff hb,← hw,sq_eq_sq_iff_eq_or_eq_neg]
    have h (x : K) : B.root z = x ↔ z = B.slope x :=
      ⟨fun e => (B.slope_root hb z).symm.trans (congrArg _ e),
        fun e => (congrArg _ e).trans (B.root_slope hb x)⟩
    rw [h,h]

theorem nonsquare (hb : B.b ≠ 0) (hd : ¬ ∃ w : K, w^2 = B.disc)
    (u v : K × K) (hx : (u,v) ≠ 0) : defect (chart B.linear) (u,v) = 0 := by
  refine chart_zero hx ?_
  intro ha
  obtain ⟨z,_,hq,_⟩ := (B.parametric hb u v).mp (aligned_iff.mp ha)
  exact hd ⟨_,(B.square_iff hb z).mpr hq⟩

end Binary

variable {K : Type*} [Field K] {l : K}

theorem punctures (hl : l ≠ 0) (t : K) :
    Admissible l t ↔ t ≠ 0 ∧ t ≠ -1 ∧ t ≠ -l⁻¹ := by
  have he : 1 + t*l = 0 ↔ t = -l⁻¹ := by
    rw [add_comm,add_eq_zero_iff_eq_neg]
    constructor
    · intro h
      apply mul_right_cancel₀ hl
      rw [h,neg_mul,inv_mul_cancel₀ hl]
    · rintro rfl
      rw [neg_mul,inv_mul_cancel₀ hl]
  rw [Admissible,ne_eq (1+t*l),he,add_comm (1:K) t,ne_eq (t+1),add_eq_zero_iff_eq_neg]

theorem three_punctures (hl : l ≠ 0) (h1 : l ≠ 1) :
    ({0,-1,-l⁻¹} : Finset K).card = 3 := by
  have ha : -1 ≠ -l⁻¹ := fun h => h1 (inv_eq_one.mp (neg_injective h).symm)
  simp [hl,ha]

end Gross
