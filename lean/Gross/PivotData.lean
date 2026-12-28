import Gross.PivotWitness
import Gross.NineData

/-! Rational witnesses for the two linear solves. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false

def chosen (i : Pos) : Bool := i == 0 || i == 2 || i == 3
def lastTwo (i : Pos) : Bool := i == 4 || i == 5
def controlV (i : Pos) : Bool := i == 0 || lastTwo i
def controlW (i : Pos) : Bool := i == 0 || i == 4

def pivotV : List ℤ := [1,0,1,-2,0,0,1,1,-1]
def pivotW : List ℤ := [0,2,-2,4,1,2,-5,2,-4]
def firstShift : List ℤ := [2,0,-1,2,0,0,0,0,0]

def stage : Data := fun i =>
  [
   [-2,0,1,-1,1,1,-1,1,1],
   [-1,0,1,1,1,-1,1,0,-1],
   [0,-1,1,0,-1,1,-1,1,1],
   [-1,0,-1,-2,1,1,-1,-1,0],
   [0,1,1,0,0,0,-1,1,1],
   [1,-1,1,1,1,0,-1,1,0],
   [1,0,-1,0,0,0,0,1,1],
   [-1,0,0,-1,1,-1,-1,0,0],
   [1,-1,1,0,1,0,-1,-1,0]].getD i.val []

def rightV : Data := fun i =>
  [
   [0,0,0,0,0,0,0,0,0],
   [0,-4,0,0,1,1,-5,-3,-3],
   [0,5,0,0,1,-2,4,3,3],
   [0,-6,0,0,0,3,-6,-6,-3],
   [0,0,0,0,0,0,0,0,0],
   [0,0,0,0,0,0,0,0,0],
   [0,6,0,0,0,-3,6,3,3],
   [0,3,0,0,0,0,3,3,0],
   [0,2,0,0,1,-2,4,0,3]].getD i.val []

def rightW : Data := fun i =>
  [
   [0,0,0,0,0,0,0,0,0],
   [1,-6,-2,-4,0,0,-5,1,-2],
   [3,2,-2,0,0,0,1,-1,2],
   [-3,-6,2,-4,0,0,-5,1,-2],
   [0,0,0,0,0,0,0,0,0],
   [-1,-2,2,0,0,0,-3,-1,-2],
   [4,8,-4,4,0,0,8,-4,4],
   [-2,0,4,0,0,0,-2,2,-4],
   [5,2,-6,0,0,0,7,-3,6]].getD i.val []

set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

lemma first : InverseRows (realTable sample) (divide rightV 3) (vector pivotV)
    (fun i => chosen i) (fun i => controlV i) 8 := by
  have h : Pass sample rightV pivotV chosen controlV 8 3 := by
    unfold Pass
    decide +kernel
  simpa using inverse_rows h

lemma second : InverseRows (realTable stage) (divide rightW 4) (vector pivotW)
    (fun i => lastTwo i) (fun i => controlW i) 9 := by
  have h : Pass stage rightW pivotW lastTwo controlW 9 4 := by
    unfold Pass
    decide +kernel
  simpa using inverse_rows h

lemma shift_check : ∀ i j : Pos,
    entry (stage i) j = entry (sample i) j -
    (if i = j then entry firstShift i else 0) := by decide +kernel

lemma v_check : ∀ i : Pos, dotZ (sample i) (entry pivotV) =
    entry firstShift i * entry pivotV i ∧ weight (sample i) ≤ 8 ∧
    |entry firstShift i| ≤ 2 ∧
    (chosen i → 1 ≤ |entry pivotV i|) ∧ (chosen i = false → entry firstShift i = 0) ∧
    |entry pivotW i| ≤ 5 := by decide +kernel

end Gross.RealNine
