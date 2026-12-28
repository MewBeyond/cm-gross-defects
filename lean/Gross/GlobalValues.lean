import Gross.Products

/-! Global units, the support of each prime generator at all eight
embeddings, and the identification of both matrices by evaluation. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue PadicInt Matrix Frame
set_option autoImplicit false

def ordinary (i : Fin 3) : FieldK := (constant i : FieldK) + α*α

theorem ordinary_unit (i : Fin 3) :
    IsIntegral ℤ (ordinary i) ∧ ∃ b : FieldK, IsIntegral ℤ b ∧ ordinary i * b = 1 := by
  have he := equation
  unfold Residue.octic at he
  unfold ordinary
  constructor
  · exact IsIntegral.add (show IsIntegral ℤ (constant i:FieldK) from isIntegral_algebraMap)
      (integral_root.mul integral_root)
  have hc : constant i = 1 ∨ constant i = 2 ∨ constant i = 3 := by unfold constant; omega
  rcases hc with h|h|h
  · refine ⟨_,is_integer [12,0,19,0,8,0,1],?_⟩
    simp [h,element_cons,show element [] = 0 by simp [element,polynomial]]
    linear_combination he
  · refine ⟨_,is_integer [-5,0,-13,0,-7,0,-1],?_⟩
    simp [h,element_cons,show element [] = 0 by simp [element,polynomial]]
    linear_combination -he
  · refine ⟨_,is_integer [4,0,9,0,6,0,1],?_⟩
    simp [h,element_cons,show element [] = 0 by simp [element,polynomial]]
    linear_combination he

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d)

lemma image_element (a : List ℤ) (j : Label) :
    embedding h j (element a) = (value a (localRoot h j) : ℚ_[p]) := by
  induction a with
  | nil => simp [element,polynomial,value]
  | cons c a ih =>
    rw [element_cons,map_add,map_mul,map_intCast,image_root,ih]
    change _ = (((c:ℤ_[p])+localRoot h j * value a (localRoot h j):ℤ_[p]) : ℚ_[p])
    push_cast
    rfl

lemma image_ordinary (i : Fin 3) (j : Four) :
    embedding h (j,true) (ordinary i) =
      (((constant i:ℤ_[p]) + points h j * points h j : ℤ_[p]) : ℚ_[p]) := by
  unfold ordinary
  rw [map_add,map_intCast,map_mul,image_root]
  push_cast
  rfl

theorem valuations (v : Verified p d) (i : Four) (j : Label) :
    ∃ u : ℤ_[p], IsUnit u ∧
      embedding h j (element (gen d i).g) =
        (p:ℚ_[p])^(if (i,true) = j then (gen d i).h else 0) * u := by
  obtain ⟨j,b⟩ := j
  have hh := v.2 i j
  simp only [regCheck,Bool.and_eq_true,decide_eq_true_eq] at hh
  have hq := precision h (points_spec h) j
  rw [image_element]
  cases b
  · obtain ⟨u,hu,he,_⟩ := unit_part (hq.neg.eval (gen d i).g) hh.1.2
    refine ⟨u,hu,?_⟩
    simpa [localRoot] using congrArg ((↑) : ℤ_[p] → ℚ_[p]) he
  · obtain ⟨u,hu,he,_⟩ := unit_part (hq.eval (gen d i).g) hh.1.1
    refine ⟨u,hu,?_⟩
    by_cases e : i = j <;>
      simpa [localRoot,places,e] using congrArg ((↑) : ℤ_[p] → ℚ_[p]) he

def logAt (L : Normalized p) (x : FieldK) (j : Label) :=
  (((p:ℚ_[p])-1)/p) * L.value (embedding h j x)

def plusMatrix (L : Normalized p) : Matrix (Fin 3) Four ℚ_[p] :=
  Matrix.of fun i j => logAt h L (ordinary i) (j,true)

def minusMatrix (L : Normalized p) : M4 ℚ_[p] :=
  Matrix.of fun i j =>
    let a := gen d i
    let t := logAt h L (element a.g)
    (t (j,true) - t (j,false)) / (a.h : ℚ_[p])

theorem matrices (L : Normalized p) :
    plusMatrix h L = units L (points h) ∧ minusMatrix h L = raw L d (points h) := by
  constructor
  · ext i j
    simp only [plusMatrix,Matrix.of_apply,logAt,image_ordinary,units,scaled]
  · ext i j
    simp only [minusMatrix,Matrix.of_apply,logAt,image_element,raw,scaled]
    rfl

end Gross.OcticField
