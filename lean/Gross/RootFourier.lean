import Gross.RootAction
import Mathlib.Tactic.LinearCombination

/-! Cyclic Fourier coordinates for a cubic and inversion without dividing by a resolvent. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

def coord (w x y z : K) : K := x + w*y + w^2*z

variable {x y z w : K}

omit [CharZero K] in
lemma cube_unity (hw : w^2+w+1 = 0) : w^3 = 1 := by
  linear_combination (w-1)*hw

omit [CharZero K] in
lemma rotation (hw : w^2+w+1 = 0) (x y z : K) :
    coord w z x y = w * coord w x y z := by
  unfold coord
  linear_combination -z*cube_unity hw

omit [CharZero K] in
lemma cube_rotation (hw : w^2+w+1 = 0) (x y z : K) :
    coord w y z x ^ 3 = coord w x y z ^ 3 := by
  rw [rotation hw z x y,rotation hw x y z,mul_pow,mul_pow,cube_unity hw,one_mul,one_mul]

omit [CharZero K] in
lemma cube_rotation' (hw : w^2+w+1 = 0) (x y z : K) :
    coord w z x y ^ 3 = coord w x y z ^ 3 := by
  rw [rotation hw x y z,mul_pow,cube_unity hw,one_mul]

variable {D : IntermediateField ℚ K}

lemma unity_exists [IsAlgClosed K] {L : K → K} (h : Constants L D) :
    ∃ w : K, w ∈ D ∧ w^2+w+1 = 0 := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (-3:K) (by decide : 0 < 2)
  let w := (t-1)/2
  have hw : w^2+w+1 = 0 := by
    unfold w
    linear_combination (1/4:K)*ht
  have hc : w^3 ∈ known ℚ (∅ : Set K) := by
    rw [cube_unity hw]
    exact one_mem _
  exact ⟨w,h.alg (of_zpow (by decide : (3 : ℤ) ≠ 0) (by rw [← zpow_natCast] at hc;exact hc)),hw⟩

lemma three_mem (hw : w^2+w+1 = 0)
    (h : x+y+z ∈ D) (ha : coord w x y z ∈ D) (hb : coord w x z y ∈ D) : x ∈ D := by
  have he : x = ((x+y+z) + coord w x y z + coord w x z y)/3 := by
    unfold coord
    linear_combination -(y+z)/3*hw
  rw [he]
  exact D.div_mem (D.add_mem (D.add_mem h ha) hb) (by simp)

lemma all_three (hw : w^2+w+1 = 0) (hm : w ∈ D)
    (h : x+y+z ∈ D) (ha : coord w x y z ∈ D) (hb : coord w x z y ∈ D) :
    x ∈ D ∧ y ∈ D ∧ z ∈ D := by
  have ha' : coord w z x y ∈ D := by rw [rotation hw]; exact D.mul_mem hm ha
  have hb' : coord w y x z ∈ D := by rw [rotation hw]; exact D.mul_mem hm hb
  have ha'' : coord w y z x ∈ D := by rw [rotation hw]; exact D.mul_mem hm ha'
  have hb'' : coord w z y x ∈ D := by rw [rotation hw]; exact D.mul_mem hm hb'
  exact ⟨three_mem hw h ha hb,three_mem hw (by rwa [show y+x+z = x+y+z by ring]) hb' ha'',
    three_mem hw (by rwa [show z+x+y = x+y+z by ring]) ha' hb''⟩

end Gross.LogTower
