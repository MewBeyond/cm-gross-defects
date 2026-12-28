import Gross.UnitLift

/-! Explicit modular inverse witnesses. Row order is false before true
in each component. Every equation is reduced by the kernel. -/

noncomputable section
namespace Gross
namespace Frame

open OcticData
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000

theorem unit509 : IsUnit (large 509 (augmented at509)) := by
  exact witnessed _ (large 509
    ((266,303,243,1),(197,153,338,1),(95,124,440,1),(0,0,0,1))) (by decide +kernel)

theorem frame509 : Certified 509 at509 := by
  refine ⟨large 509 ((127,471,292,52),(168,422,88,252),(498,14,340,47),(418,98,76,270)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact witnessed _ (large 509
      ((482,246,240,499),(174,291,207,343),(4,214,322,140),(427,80,43,169))) (by decide +kernel)
  · intro b
    cases b
    · exact witnessed _ (large 509
        ((1,0,0,0),(0,0,1,0),(127,471,292,52),(498,14,340,47))) (by decide +kernel)
    · exact witnessed _ (large 509
        ((215,222,166,371),(31,245,347,476),(1,0,0,0),(0,0,1,0))) (by decide +kernel)
  · intro b c
    cases b <;> cases c
    · exact witnessed _ (small 509 ((201,351),(2,356))) (by decide +kernel)
    · exact witnessed _ (small 509 ((423,349),(434,272))) (by decide +kernel)
    · exact witnessed _ (small 509 ((255,109),(55,122))) (by decide +kernel)
    · exact witnessed _ (small 509 ((457,92),(452,255))) (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)

theorem unit1619 : IsUnit (large 1619 (augmented at1619)) := by
  exact witnessed _ (large 1619
    ((1207,441,853,1),(458,1456,1602,1),(1224,719,395,1),(0,0,0,1))) (by decide +kernel)

theorem frame1619 : Certified 1619 at1619 := by
  refine ⟨large 1619 ((443,449,791,1001),(779,1567,58,268),(790,1450,476,266),(1483,485,535,367)),⟨?_,?_,?_,?_,?_,?_⟩⟩
  · exact witnessed _ (large 1619
      ((203,2,1569,535),(317,136,532,714),(1135,990,388,374),(245,203,24,1584))) (by decide +kernel)
  · intro b
    cases b
    · exact witnessed _ (large 1619
        ((1,0,0,0),(0,0,1,0),(443,449,791,1001),(790,1450,476,266))) (by decide +kernel)
    · exact witnessed _ (large 1619
        ((550,1539,149,806),(1511,1004,647,610),(1,0,0,0),(0,0,1,0))) (by decide +kernel)
  · intro b c
    cases b <;> cases c
    · exact witnessed _ (small 1619 ((1219,905),(1480,1166))) (by decide +kernel)
    · exact witnessed _ (small 1619 ((41,1339),(414,1444))) (by decide +kernel)
    · exact witnessed _ (small 1619 ((1440,1353),(1472,1027))) (by decide +kernel)
    · exact witnessed _ (small 1619 ((993,1486),(542,238))) (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)
  · exact Matrix.ext (by decide +kernel)

end Frame
end Gross
