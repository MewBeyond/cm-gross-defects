import Gross.OrbitSize
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.FieldTheory.Minpoly.Basic
import Mathlib.Tactic.Linarith

/-! Small conjugacy orbits give zero correlation with every signed
matrix coefficient. The auxiliary elements may have nonzero valuations. -/

noncomputable section
namespace Gross.Degree

open Module Matrix Polynomial
open scoped Classical
set_option autoImplicit false

variable {G I : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  (A : Action G I)

def columnSum (r : G → ℚ) (j : I) : I → ℚ :=
  ∑ g, r g • (A.ρ g).col j

lemma rotate (r : G → ℚ) (j : I) (a : G) :
    orbit A (columnSum A r j) a = columnSum A (fun g => r (a⁻¹*g)) j := by
  unfold orbit columnSum
  rw [Matrix.mulVec_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ (fun g => ?_)
  change _ = r (a⁻¹*(a*g)) • (A.ρ (a*g)).col j
  rw [inv_mul_cancel_left,map_mul,Matrix.mulVec_smul]
  rfl

lemma no_small_orbit {Ω : Type} [Field Ω] (r : G → ℚ) (b : G → Ω)
    (P : Ω[X]) (hp : P ≠ 0) (hdeg : P.natDegree < 2*Fintype.card I)
    (hz : ∀ a, P.eval (b a) = 0)
    (hr : ∀ a d, b a = b d → ∀ g, r (a⁻¹*g) = r (d⁻¹*g)) (j : I) :
    columnSum A r j = 0 := by
  by_contra h
  obtain ⟨J,inst,f,hc,hf⟩ := doubled A h
  letI := inst
  have hi : Function.Injective (b ∘ f) := by
    intro x y he
    apply hf
    simp only [Function.comp_apply,rotate]
    exact congrArg (fun q => columnSum A q j) (funext (hr _ _ he))
  apply hp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hi (fun i => hz (f i))
  rwa [Fintype.card_prod,Fintype.card_bool,hc,mul_comm]

def vanishes (r : G → ℚ) := ∀ i j, (∑ g, r g * A.ρ g i j) = 0

lemma small {E Ω : Type} [Field E] [NumberField E] [Field Ω] [CharZero Ω]
    (σ : G → (E →ₐ[ℚ] Ω)) (x : E) (r : G → ℚ)
    (hdeg : (minpoly ℚ x).natDegree < 2 * Fintype.card I)
    (hr : ∀ a d, σ a x = σ d x → ∀ g, r (a⁻¹*g) = r (d⁻¹*g)) :
    vanishes A r := by
  let P := (minpoly ℚ x).map (algebraMap ℚ Ω)
  have hn : P ≠ 0 := (Polynomial.map_ne_zero_iff
    (algebraMap ℚ Ω).injective).mpr (minpoly.ne_zero (Algebra.IsIntegral.isIntegral x))
  have hz (g : G) : P.eval (σ g x) = 0 := by
    unfold P
    rw [Polynomial.eval_map,← Polynomial.aeval_def]
    exact minpoly.aeval_algHom ℚ (σ g) x
  have hdeg' : P.natDegree < 2 * Fintype.card I := by
    exact lt_of_le_of_lt (Polynomial.natDegree_map_le) hdeg
  intro i j
  have e := no_small_orbit A r (fun g => σ g x) P hn hdeg' hz hr j
  simpa only [columnSum,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,
    Matrix.col_apply,Pi.zero_apply] using congrFun e i

lemma constant (t : ℚ) : vanishes A (fun _ => t) := by
  intro i j
  obtain ⟨c,hc⟩ := A.negative
  have e := Equiv.sum_comp (Equiv.mulLeft c) (fun g : G => t * A.ρ g i j)
  simp only [Equiv.coe_mulLeft,map_mul,hc,Matrix.neg_mul,Matrix.one_mul,
    Matrix.neg_apply,mul_neg,Finset.sum_neg_distrib] at e
  linarith

end Gross.Degree
