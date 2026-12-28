import Gross.TwinData
import Gross.FrameChecks
import Gross.Punctured

/-! Separate modular inverses and chart checks for both fields. -/

noncomputable section
namespace Gross.Twin

open OcticData Frame LocalSquare PadicInt
set_option autoImplicit false
set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

theorem unit_false : IsUnit (large 101 (augmented (table false))) := by
  exact witnessed _ (large 101
    ((69,44,29,1),(18,31,95,1),(79,54,97,1),(0,0,0,1))) (by decide +kernel)

theorem frame_false : Certified 101 (table false) := by
  refine ⟨large 101 ((58,50,42,25),(95,34,75,43),(3,90,0,91),(10,29,54,65)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact witnessed _ (large 101
      ((31,69,97,28),(33,44,98,79),(2,17,46,94),(82,96,89,84))) (by decide +kernel)
  · intro b
    cases b
    · exact witnessed _ (large 101
        ((1,0,0,0),(0,0,1,0),(58,50,42,25),(3,90,0,91))) (by decide +kernel)
    · exact witnessed _ (large 101
        ((55,9,52,85),(57,100,84,88),(1,0,0,0),(0,0,1,0))) (by decide +kernel)
  · intro b c
    cases b <;> cases c
    · exact witnessed _ (Frame.small 101 ((33,100),(89,86))) (by decide +kernel)
    · exact witnessed _ (Frame.small 101 ((55,15),(45,96))) (by decide +kernel)
    · exact witnessed _ (Frame.small 101 ((75,18),(2,60))) (by decide +kernel)
    · exact witnessed _ (Frame.small 101 ((74,58),(10,0))) (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)

theorem unit_true : IsUnit (large 101 (augmented (table true))) := by
  exact witnessed _ (large 101
    ((69,44,29,1),(18,31,95,1),(79,54,97,1),(0,0,0,1))) (by decide +kernel)

theorem frame_true : Certified 101 (table true) := by
  refine ⟨large 101 ((14,78,62,47),(97,59,23,95),(83,90,81,89),(37,30,93,58)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact witnessed _ (large 101
      ((78,30,65,48),(11,45,86,83),(34,25,81,61),(82,63,39,1))) (by decide +kernel)
  · intro b
    cases b
    · exact witnessed _ (large 101
        ((1,0,0,0),(0,0,1,0),(14,78,62,47),(83,90,81,89))) (by decide +kernel)
    · exact witnessed _ (large 101
        ((64,42,36,47),(30,98,85,87),(1,0,0,0),(0,0,1,0))) (by decide +kernel)
  · intro b c
    cases b <;> cases c
    · exact witnessed _ (Frame.small 101 ((77,42),(60,8))) (by decide +kernel)
    · exact witnessed _ (Frame.small 101 ((39,53),(99,1))) (by decide +kernel)
    · exact witnessed _ (Frame.small 101 ((18,47),(99,70))) (by decide +kernel)
    · exact witnessed _ (Frame.small 101 ((40,64),(9,28))) (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)


theorem invertible (s : Bool) : IsUnit (large 101 (augmented (table s))) := by
  cases s
  · exact unit_false
  · exact unit_true

theorem certified (s : Bool) : Certified 101 (table s) := by
  cases s
  · exact frame_false
  · exact frame_true

lemma nonsquare : ¬ ∃ w : ZMod 101, w^2 = 94 := by
  rintro ⟨w,hw⟩
  have h : w ≠ 0 := by
    rintro rfl
    exact (by decide +kernel : (0:ZMod 101)^2 ≠ 94) hw
  have e := ZMod.pow_card_sub_one_eq_one h
  rw [show 101-1 = 2*50 from rfl,pow_mul,hw] at e
  exact (by decide +kernel : (94:ZMod 101)^50 ≠ 1) e

theorem absent {T : Binary Qp} (h : Matches T (table false)) :
    T.b ≠ 0 ∧ ¬ ∃ w : Qp, w^2 = T.disc := by
  obtain ⟨hb,δ,he,hr⟩ := reduced h (by decide +kernel)
  have hd : toZMod δ = 94 := hr.trans (by decide +kernel)
  refine ⟨hb,?_⟩
  rw [he]
  intro hw
  obtain ⟨w,hs⟩ := necessary δ hw
  exact nonsquare ⟨w,hs.trans hd⟩

theorem present {T : Binary Qp} (h : Matches T (table true)) :
    T.b ≠ 0 ∧ T.disc ≠ 0 ∧ ∃ w : Qp, w^2 = T.disc := by
  obtain ⟨hb,δ,he,hr⟩ := reduced h (by decide +kernel)
  have hd : toZMod δ = 96 := hr.trans (by decide +kernel)
  have hn : δ ≠ 0 := by
    intro e
    rw [e,map_zero] at hd
    exact (by decide +kernel : (0 : ZMod 101) ≠ 96) hd
  have ha : toZMod (46:Zp) = 46 := map_natCast _ 46
  obtain ⟨w,hw,_⟩ := sufficient δ 46 (by rw [ha,hd]; decide +kernel)
    (by rw [ha]; decide +kernel)
  exact ⟨hb,he ▸ PadicInt.coe_ne_zero.mpr hn,(w:Qp),
    by rw [he,← coe_pow,hw]⟩

end Gross.Twin
