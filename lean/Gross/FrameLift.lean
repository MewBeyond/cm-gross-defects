import Gross.Frames
import Gross.SquareClass

/-! Lift a finite matrix certificate by solving right division problems
over the local integer ring. No choice of lifts of the chart is required. -/

noncomputable section
namespace Gross
namespace Frame

open Matrix PadicInt OcticData
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {D : Type} [Fintype D] [DecidableEq D]

theorem unit_lift {A : Matrix D D ℤ_[p]} (h : IsUnit (toZMod.mapMatrix A)) :
    IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det] at h
  rw [Matrix.isUnit_iff_isUnit_det,PadicInt.isUnit_iff]
  exact LocalSquare.residue_unit h.ne_zero

theorem divide (A B : Matrix D D ℤ_[p]) (X : Matrix D D (ZMod p))
    (ha : IsUnit (toZMod.mapMatrix A)) (he : X * toZMod.mapMatrix A = toZMod.mapMatrix B) :
    ∃ Y, Y * A = B ∧ toZMod.mapMatrix Y = X := by
  have hd := (Matrix.isUnit_iff_isUnit_det A).mp (unit_lift ha)
  have hy : B * A⁻¹ * A = B := Matrix.nonsing_inv_mul_cancel_right A B hd
  exact ⟨_,hy,ha.mul_left_inj.mp (by rw [← map_mul,hy,he])⟩

theorem lift (R : M4 ℤ_[p]) {P₀ : M4 (ZMod p)} {J₀ T₀ : M2 (ZMod p)}
    (h : Good (toZMod.mapMatrix R) P₀ J₀ T₀) :
    ∃ P J T, Good R P J T ∧ toZMod.mapMatrix T = T₀ := by
  have hs (b) : IsUnit (toZMod.mapMatrix (stack R b)) := by rw [map_stack]; exact h.full b
  obtain ⟨P,hP,eP⟩ := divide (stack R false) (stack R true) P₀ (hs false)
    (by rw [map_stack,map_stack,h.system])
  have hb (b c) : IsUnit (toZMod.mapMatrix (piece P b c)) := by
    rw [map_piece,eP]
    exact h.parts b c
  obtain ⟨J,hJ,eJ⟩ := divide (piece P true false) (piece P false false) J₀
    (hb true false) (by rw [map_piece,map_piece,eP,h.align])
  obtain ⟨T,hT,eT⟩ := divide (piece P false true) (J * piece P true true) T₀
    (hb false true) (by rw [map_mul,map_piece,map_piece,eP,eJ,h.final])
  exact ⟨P,J,T,⟨unit_lift h.reg,fun b => unit_lift (hs b),
    fun b c => unit_lift (hb b c),hP,hJ,hT⟩,eT⟩

def atField (A : M4 ℤ_[p]) : M4 ℚ_[p] :=
  (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).mapMatrix A

def vec (v : Vec) : Four → ℤ
  | (false,false) => v.1
  | (false,true) => v.2.1
  | (true,false) => v.2.2.1
  | (true,true) => v.2.2.2

def matrix (s : Square) : Four → Four → ℤ
  | (false,false) => vec s.1
  | (false,true) => vec s.2.1
  | (true,false) => vec s.2.2.1
  | (true,true) => vec s.2.2.2

def small (p : ℕ) (s : Mat) : M2 (ZMod p) := Matrix.of fun i j =>
  ((if i then (if j then s.2.2 else s.2.1)
      else (if j then s.1.2 else s.1.1)) : ℤ)

def large (p : ℕ) (s : Square) : M4 (ZMod p) := Matrix.of fun i j => (matrix s i j : ZMod p)

def Certified (p : ℕ) (d : Table) : Prop :=
  ∃ P, Good (large p d.R) P (small p d.J) (small p d.T)

theorem certified_chart (R : M4 ℤ_[p]) (d : Table) (h : Certified p d)
    (hr : toZMod.mapMatrix R = large p d.R) :
    Function.Injective (atField R).mulVecLin ∧
    ∃ (B : Blocks (localPair (atField R).mulVecLin)) (T : Binary ℚ_[p]),
      B.transv.toLinearMap = T.linear ∧ LocalSquare.Matches T d := by
  obtain ⟨P₀,h₀⟩ := h
  rw [← hr] at h₀
  obtain ⟨P,J,T,hf,he⟩ := lift R h₀
  let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
  have hq := Good.map f hf
  refine ⟨Matrix.mulVec_injective_iff_isUnit.mpr hq.reg,blocks hq,
    binary (f.mapMatrix T),transv hq,T false false,T false true,T true false,T true true,
    rfl,?_,?_,?_,?_⟩
  · exact congrArg (fun M => M false false) he
  · exact congrArg (fun M => M false true) he
  · exact congrArg (fun M => M true false) he
  · exact congrArg (fun M => M true true) he

end Frame
end Gross
