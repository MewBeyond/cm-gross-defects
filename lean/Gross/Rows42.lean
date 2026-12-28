import Gross.RowTest

/-! Integer rows 42 to 62. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4000000

lemma group42 : cell 42 ∧ cell 43 ∧ cell 44 := by
  unfold cell
  decide +kernel

lemma group45 : cell 45 ∧ cell 46 ∧ cell 47 := by
  unfold cell
  decide +kernel

lemma group48 : cell 48 ∧ cell 49 ∧ cell 50 := by
  unfold cell
  decide +kernel

lemma group51 : cell 51 ∧ cell 52 ∧ cell 53 := by
  unfold cell
  decide +kernel

lemma group54 : cell 54 ∧ cell 55 ∧ cell 56 := by
  unfold cell
  decide +kernel

lemma group57 : cell 57 ∧ cell 58 ∧ cell 59 := by
  unfold cell
  decide +kernel

lemma group60 : cell 60 ∧ cell 61 ∧ cell 62 := by
  unfold cell
  decide +kernel

end Gross.RealNine
