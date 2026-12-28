import Gross.RowTest

/-! Integer rows 21 to 41. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

lemma group21 : cell 21 ∧ cell 22 ∧ cell 23 := by
  unfold cell
  decide +kernel

lemma group24 : cell 24 ∧ cell 25 ∧ cell 26 := by
  unfold cell
  decide +kernel

lemma group27 : cell 27 ∧ cell 28 ∧ cell 29 := by
  unfold cell
  decide +kernel

lemma group30 : cell 30 ∧ cell 31 ∧ cell 32 := by
  unfold cell
  decide +kernel

lemma group33 : cell 33 ∧ cell 34 ∧ cell 35 := by
  unfold cell
  decide +kernel

lemma group36 : cell 36 ∧ cell 37 ∧ cell 38 := by
  unfold cell
  decide +kernel

lemma group39 : cell 39 ∧ cell 40 ∧ cell 41 := by
  unfold cell
  decide +kernel

end Gross.RealNine
