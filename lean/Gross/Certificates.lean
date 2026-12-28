import Gross.OcticData

/-! Closed arithmetic reductions are performed by the kernel. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

namespace OcticData

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

theorem prime509 : Nat.Prime 509 := by decide +kernel
theorem prime1619 : Nat.Prime 1619 := by decide +kernel

theorem signs : [0,1,2,3,5].map f = [11,-1,1,-1,31] := by decide +kernel

theorem certificate509 : certificate at509 = true ∧ at509.delta = 212 := by decide +kernel
theorem certificate1619 : certificate at1619 = true ∧ at1619.delta = 514 := by decide +kernel

theorem no_root509 : ¬ ∃ w : ZMod 509, w^2 = 212 := by
  letI : Fact (Nat.Prime 509) := ⟨prime509⟩
  rintro ⟨w,hw⟩
  have h : w ≠ 0 := by
    rintro rfl
    exact (by decide +kernel : (0:ZMod 509)^2 ≠ 212) hw
  have e := ZMod.pow_card_sub_one_eq_one h
  rw [show 509-1 = 2*254 from rfl,pow_mul,hw] at e
  exact (by decide +kernel : (212:ZMod 509)^254 ≠ 1) e

theorem root1619 : (335:ZMod 1619)^2 = 514 ∧ (2*335:ZMod 1619) ≠ 0 :=
  by decide +kernel

end OcticData
end Gross
