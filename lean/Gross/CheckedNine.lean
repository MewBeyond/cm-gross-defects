import Gross.Rows00
import Gross.Rows21
import Gross.Rows42
import Gross.Rows63
import Mathlib.Tactic.FinCases

/-! The real obstruction passes all 84 coefficient and margin tests. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

theorem every : ∀ i : Slot, cell i := by
  intro i
  fin_cases i
  · exact group00.1
  · exact group00.2.1
  · exact group00.2.2
  · exact group03.1
  · exact group03.2.1
  · exact group03.2.2
  · exact group06.1
  · exact group06.2.1
  · exact group06.2.2
  · exact group09.1
  · exact group09.2.1
  · exact group09.2.2
  · exact group12.1
  · exact group12.2.1
  · exact group12.2.2
  · exact group15.1
  · exact group15.2.1
  · exact group15.2.2
  · exact group18.1
  · exact group18.2.1
  · exact group18.2.2
  · exact group21.1
  · exact group21.2.1
  · exact group21.2.2
  · exact group24.1
  · exact group24.2.1
  · exact group24.2.2
  · exact group27.1
  · exact group27.2.1
  · exact group27.2.2
  · exact group30.1
  · exact group30.2.1
  · exact group30.2.2
  · exact group33.1
  · exact group33.2.1
  · exact group33.2.2
  · exact group36.1
  · exact group36.2.1
  · exact group36.2.2
  · exact group39.1
  · exact group39.2.1
  · exact group39.2.2
  · exact group42.1
  · exact group42.2.1
  · exact group42.2.2
  · exact group45.1
  · exact group45.2.1
  · exact group45.2.2
  · exact group48.1
  · exact group48.2.1
  · exact group48.2.2
  · exact group51.1
  · exact group51.2.1
  · exact group51.2.2
  · exact group54.1
  · exact group54.2.1
  · exact group54.2.2
  · exact group57.1
  · exact group57.2.1
  · exact group57.2.2
  · exact group60.1
  · exact group60.2.1
  · exact group60.2.2
  · exact group63.1
  · exact group63.2.1
  · exact group63.2.2
  · exact group66.1
  · exact group66.2.1
  · exact group66.2.2
  · exact group69.1
  · exact group69.2.1
  · exact group69.2.2
  · exact group72.1
  · exact group72.2.1
  · exact group72.2.2
  · exact group75.1
  · exact group75.2.1
  · exact group75.2.2
  · exact group78.1
  · exact group78.2.1
  · exact group78.2.2
  · exact group81.1
  · exact group81.2.1
  · exact group81.2.2

theorem positive : validates sample polynomials squares multipliers := by
  have ha := funext fun i => (every i).1
  have hb := funext fun i => (every i).2.1
  change ∀ i, dominant (fun j => rows j instanceTerms) (fun j => rows j errors) i = true
  rw [ha,hb]
  exact fun i => (every i).2.2

end Gross.RealNine
