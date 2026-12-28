import Gross.DiscZero
import Gross.DiscOne

/-! An unconditional statement for the signed system of every integral lift of the displayed residue matrix. -/

noncomputable section
namespace Gross.Disc

open Matrix Function Slice Submodule
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

open PadicInt

def detect {K : Type} [CommRing K] (R : M14 K) : M14 K :=
  Matrix.of ![row 0,row 1,row 2,row 3,row 4,row 7,R 0,R 1,R 2,R 3,R 4,R 7,row 5,R 5]

def dinv : M14 F :=
  Matrix.of ![![1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    ![126,139,102,173,38,67,203,56,208,200,11,231,186,214],
    ![0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    ![29,126,161,118,112,99,16,17,228,99,137,214,50,103],
    ![163,59,225,119,99,70,201,90,13,109,116,11,30,137],
    ![129,67,12,228,39,193,162,16,43,52,109,200,145,99],
    ![41,21,110,209,188,173,46,227,33,43,13,208,122,228],
    ![74,176,161,112,94,37,7,216,227,16,90,56,177,17],
    ![4,111,160,207,52,6,65,7,46,162,201,203,100,16]]

theorem detect_unit : IsUnit (detect residue) :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse
    (cert14 (detect residue) dinv (by decide +kernel)))

theorem residue_unit : IsUnit residue :=
  (Matrix.isUnit_iff_isUnit_det _).mpr (Matrix.isUnit_det_of_right_inverse inv_residue)

lemma map_detect {K T : Type} [CommRing K] [CommRing T] (φ : K →+* T) (R : M14 K) :
    (detect R).map φ = detect (R.map φ) := by
  ext i j
  fin_cases i <;> simp [detect,map_row]

theorem on_pencil {K : Type} [Field K] [CharZero K] {R : M14 K} {t : K} {x : D → K}
    (hr : IsUnit R) (hd : IsUnit (detect R)) (hx : pencil R *ᵥ x = rhs t) :
    defect (signed R.mulVecLin) (0,x) = 0 := by
  have h := marked _ _ _ hx
  have hn : x ≠ 0 := fun h0 => one_ne_zero (h.2.2.symm.trans (congrFun h0 13))
  rw [anti (Matrix.mulVec_injective_iff_isUnit.mpr hr) hn,defect_zero_iff hn]
  intro y hy
  obtain ⟨a,ha⟩ := hy 5
  have hz (k : Fin 6) : localPair R.mulVecLin (silent k) x = 0 :=
    Prod.ext (h.1 k).1 (h.1 k).2
  have hc (k : Fin 6) : localPair R.mulVecLin (silent k) y =
      a • localPair R.mulVecLin (silent k) x := by
    have hg := hy (silent k)
    rw [hz,along_zero] at hg
    rw [hg,hz,smul_zero]
  have first (i : D) (e : localPair R.mulVecLin i y = a • localPair R.mulVecLin i x) :
      row i ⬝ᵥ y = a • (row i ⬝ᵥ x) := by
    rw [row_dot,row_dot]
    exact congrArg Prod.fst e
  have second (i : D) (e : localPair R.mulVecLin i y = a • localPair R.mulVecLin i x) :
      R i ⬝ᵥ y = a • (R i ⬝ᵥ x) := congrArg Prod.snd e
  refine ⟨a,Matrix.mulVec_injective_iff_isUnit.mpr hd ?_⟩
  rw [Matrix.mulVec_smul]
  funext i
  fin_cases i
  · exact first (silent 0) (hc 0)
  · exact first (silent 1) (hc 1)
  · exact first (silent 2) (hc 2)
  · exact first (silent 3) (hc 3)
  · exact first (silent 4) (hc 4)
  · exact first (silent 5) (hc 5)
  · exact second (silent 0) (hc 0)
  · exact second (silent 1) (hc 1)
  · exact second (silent 2) (hc 2)
  · exact second (silent 3) (hc 3)
  · exact second (silent 4) (hc 4)
  · exact second (silent 5) (hc 5)
  · exact first 5 ha
  · exact second 5 ha

variable {M : M14 Integral}

lemma affine_general (A : M14 Local) :
    ∃ u v : Local × (D → Local), ∀ t : Local, (0,A *ᵥ rhs t) = u + t • v := by
  let e : D → Local := Pi.single 12 1
  refine ⟨(0,A *ᵥ rhs 0),(0,A *ᵥ e),fun t => ?_⟩
  have he : rhs t = rhs 0 + t • e := by
    funext i
    fin_cases i <;> simp [e,rhs]
  rw [he,Matrix.mulVec_add,Matrix.mulVec_smul]
  simp

theorem affine_parameter (M : M14 Integral) :
    ∃ u v, ∀ t : Local, parameter M t = u + t • v :=
  affine_general (pencil (M.map (incl 233)))⁻¹

/-- Every marked parameter has defect zero. The pullback of the closed
second superlevel is not a finite Boolean combination of polynomial equations. -/
theorem regulator_line (hm : M.map toZMod = residue) :
    (∀ t, (parameter M t).2 12 = t ∧ (parameter M t).2 13 = 1 ∧
      defect (signed (M.map (incl 233)).mulVecLin) (parameter M t) = 0) ∧
    ¬ Test Local {t | parameter M t ∈ closure
      {v | v ≠ 0 ∧ 2 ≤ defect (signed (M.map (incl 233)).mulVecLin) v}} := by
  refine ⟨?_,transfer residue_unit pencil_unit Zero.diagram One.diagram hm⟩
  have hr : IsUnit M := Gross.Frame.unit_lift (by
    change IsUnit (M.map toZMod)
    rw [hm]
    exact residue_unit)
  have hp : IsUnit (pencil M) := Gross.Frame.unit_lift (by
    have e : (pencil M).map toZMod = pencil (M.map toZMod) := map_pencil _ _
    change IsUnit ((pencil M).map toZMod)
    rw [e,hm]
    exact pencil_unit)
  have hd : IsUnit (detect M) := Gross.Frame.unit_lift (by
    change IsUnit ((detect M).map toZMod)
    rw [map_detect,hm]
    exact detect_unit)
  intro t
  have h := line_equation hp t
  have e := (marked _ _ _ h).2
  exact ⟨e.1,e.2,on_pencil (hr.map (incl 233).mapMatrix)
    (by rw [← map_detect]; exact hd.map (incl 233).mapMatrix) h⟩

end Gross.Disc
