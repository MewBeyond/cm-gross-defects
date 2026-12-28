import Gross.CheckedRows

/-! Exact integer reduction in the kernel for both coefficient matrices
and the perturbed diagonal margins. Small groups keep memory use bounded. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem sample_entries : ∀ i j : Pos, |entry (sample i) j| ≤ 1 ∧
    (i = j → entry (sample i) j = 0) := by decide +kernel

def cell (i : Slot) : Prop :=
  rows i instanceTerms = coeffRow i ∧ rows i errors = errRow i ∧
    dominant coeffRow errRow i = true

end Gross.RealNine
