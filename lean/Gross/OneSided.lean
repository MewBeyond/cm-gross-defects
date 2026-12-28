import Gross.Principal

/-! The octic case from the principal idele equations. -/

noncomputable section
namespace Gross.OcticField

open Residue OcticData ImageTest Frame Module
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d) (L : Normalized p)

def sumMatrix : M4 ℚ_[p] := Matrix.of fun i j =>
  let a := gen d i
  let t := logAt h L (element a.g)
  (t (j,true) + t (j,false)) / (a.h : ℚ_[p])

lemma swap_log (x : FieldK) (j : Four) (b : Bool) :
    logAt h L (conjugate x) (j,b) = logAt h L x (j,!b) := by
  rw [logAt,logAt,opposite]

lemma both_signs (v : Verified p d) (hd : Divisors p d) {c : Tuple Four ℚ_[p]}
    (r : Principal h L c) : (sumMatrix h L).mulVecLin (total c) = vtotal c ∧
    (minusMatrix h L).mulVecLin (diff c) = vdiff c := by
  constructor
  · funext i
    let a := gen d i
    let x := element a.g
    have hp : (a.h:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).1.ne'
    have he := generator_equations h L v hd r i
    apply mul_left_cancel₀ hp
    calc
      _ = logSum h L x c + logSum h L (conjugate x) c := by
        change _ * (∑ j, (logAt h L x (j,true) + logAt h L x (j,false)) /
          (a.h:ℚ_[p]) * total c j) = _
        rw [Finset.mul_sum,logSum,logSum,← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc,mul_div_cancel₀ _ hp,swap_log,swap_log]
        simp only [Bool.not_true,Bool.not_false,total]
        ring
      _ = _ := by rw [he.1,he.2,vtotal,mul_add]
  · funext i
    let a := gen d i
    let x := element a.g
    have hp : (a.h:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).1.ne'
    have he := generator_equations h L v hd r i
    apply mul_left_cancel₀ hp
    calc
      _ = logSum h L x c - logSum h L (conjugate x) c := by
        change _ * (∑ j, (logAt h L x (j,true) - logAt h L x (j,false)) /
          (a.h:ℚ_[p]) * diff c j) = _
        rw [Finset.mul_sum,logSum,logSum,← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        rw [← mul_assoc,mul_div_cancel₀ _ hp,swap_log,swap_log]
        simp only [Bool.not_true,Bool.not_false,diff]
        ring
      _ = _ := by rw [he.1,he.2,vdiff,mul_sub]

variable {W : Type} [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
  {f : Label → W →ₗ[ℚ_[p]] ℚ_[p] × ℚ_[p]}

/-- Field-theoretic input. The lower bound is the one obtained from
the dimension of local characters and the rank bound for p-units. -/
structure CharacterData (f : Label → W →ₗ[ℚ_[p]] ℚ_[p] × ℚ_[p]) : Prop where
  separates : Separates f
  cyclotomic : Cyclo f
  dimension : 5 ≤ finrank ℚ_[p] W
  diagonal : ∀ w, Principal h L (fun i => f i w)

theorem reciprocity (v : Verified p d) (hd : Divisors p d)
    (hg : IsUnit (Frame.large p (augmented d))) (hp : 3 ≤ p)
    (D : CharacterData h L f) :
    Reciprocity f (plusMatrix h L).mulVecLin (sumMatrix h L).mulVecLin
      (minusMatrix h L).mulVecLin := by
  have hn : Necessary f (plusMatrix h L).mulVecLin (sumMatrix h L).mulVecLin
      (minusMatrix h L).mulVecLin :=
    fun w => ⟨ordinary_equations h L v (D.diagonal w),both_signs h L v hd (D.diagonal w)⟩
  have hu : UnitMatches d (plusMatrix h L).mulVecLin := by
    rw [(matrices h L).1]
    exact plus L d _ hp v (precision h (points_spec h))
  have hr := plus_rank hu (fun a => (norms D.cyclotomic hn a).1) hg
  exact sufficient (false,false) D.separates D.cyclotomic
    (by simpa [Four] using D.dimension) hn hr

end Gross.OcticField
