import Gross.RowTest

/-! Integer rows 0 to 20. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

lemma group00 : cell 0 ∧ cell 1 ∧ cell 2 := by
  unfold cell
  decide +kernel

lemma group03 : cell 3 ∧ cell 4 ∧ cell 5 := by
  unfold cell
  decide +kernel

lemma group06 : cell 6 ∧ cell 7 ∧ cell 8 := by
  unfold cell
  decide +kernel

lemma group09 : cell 9 ∧ cell 10 ∧ cell 11 := by
  unfold cell
  decide +kernel

lemma group12 : cell 12 ∧ cell 13 ∧ cell 14 := by
  unfold cell
  decide +kernel

lemma group15 : cell 15 ∧ cell 16 ∧ cell 17 := by
  unfold cell
  decide +kernel

lemma group18 : cell 18 ∧ cell 19 ∧ cell 20 := by
  unfold cell
  decide +kernel

end Gross.RealNine
