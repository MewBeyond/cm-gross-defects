import Gross.RowTest

/-! Integer rows 63 to 83. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

lemma group63 : cell 63 ∧ cell 64 ∧ cell 65 := by
  unfold cell
  decide +kernel

lemma group66 : cell 66 ∧ cell 67 ∧ cell 68 := by
  unfold cell
  decide +kernel

lemma group69 : cell 69 ∧ cell 70 ∧ cell 71 := by
  unfold cell
  decide +kernel

lemma group72 : cell 72 ∧ cell 73 ∧ cell 74 := by
  unfold cell
  decide +kernel

lemma group75 : cell 75 ∧ cell 76 ∧ cell 77 := by
  unfold cell
  decide +kernel

lemma group78 : cell 78 ∧ cell 79 ∧ cell 80 := by
  unfold cell
  decide +kernel

lemma group81 : cell 81 ∧ cell 82 ∧ cell 83 := by
  unfold cell
  decide +kernel

end Gross.RealNine
