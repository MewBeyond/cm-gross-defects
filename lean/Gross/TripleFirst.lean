import Gross.TripleBases
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Counting when the two geometric roots are conjugate. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

variable {D : M4 F} (B : Data D) {ρ : ResidueMap F F}

lemma anisotropic (h : Fits ρ false B) (X Y : F) :
    IsUnit (pf X Y (B.tail X Y)) ↔ (X,Y) ≠ 0 := by
  constructor
  · intro hu hz
    obtain ⟨rfl,rfl⟩ := Prod.mk_eq_zero.mp hz
    simp [pf,Data.tail] at hu
  · intro hh
    by_cases hx : X = 0
    · subst X
      have hy : Y ≠ 0 := fun e => hh (Prod.ext rfl e)
      have u := Norm.reverse_unit B h 0
      have e := pf_scale B 0 1 Y
      rw [mul_zero,mul_one] at e
      rw [e]
      exact ((isUnit_iff_ne_zero.mpr hy).pow 2).mul u
    obtain ⟨c,hc⟩ := Layer.select_scalar (b := Y) (isUnit_iff_ne_zero.mpr hx)
    have e := pf_scale B 1 c X
    rw [mul_one,← mul_comm c X,← hc] at e
    rw [e]
    exact ((isUnit_iff_ne_zero.mpr hx).pow 2).mul (h.absent c)

lemma detect_onto (h : Fits ρ false B) {x : Vec F} (hx : x ≠ 0) :
    Surjective (detect B x) := by
  rw [← LinearMap.range_eq_top]
  by_contra he
  obtain ⟨f,hf,hg⟩ := (LinearMap.range (detect B x)).exists_dual_map_eq_bot_of_lt_top
    (lt_top_iff_ne_top.mpr he) inferInstance
  let c := f (1,0)
  let d := f (0,1)
  have e (u : F × F) : f u = c*u.1 + d*u.2 := by
    conv_lhs => rw [show u = u.1 • ((1,0) : F × F) + u.2 • ((0,1) : F × F) by simp]
    rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_comm u.1,mul_comm u.2]
  have hne : (c,d) ≠ 0 := by
    intro hh
    obtain ⟨h₁,h₂⟩ := Prod.mk_eq_zero.mp hh
    exact hf (LinearMap.ext fun u => by rw [e,h₁,h₂,zero_mul,zero_mul,add_zero];rfl)
  apply hx
  apply inject B c d x ((anisotropic B h _ _).mpr hne)
  intro y
  have hm : f (detect B x y) ∈ (LinearMap.range (detect B x)).map f :=
    ⟨_,⟨y,rfl⟩,rfl⟩
  rw [hg,Submodule.mem_bot,e] at hm
  rw [linear]
  exact hm

lemma first_detect (h : Fits ρ false B) (x y : Vec F) :
    test B x y ↔ detect B x y ≠ 0 := by
  unfold test
  dsimp only
  rw [anisotropic B h]
  change _ ↔ (pair B 1 0 x y,pair B 0 1 x y) ≠ 0
  simp only [Ne,Prod.mk_eq_zero,neg_eq_zero,and_comm]

end Gross.Triple
