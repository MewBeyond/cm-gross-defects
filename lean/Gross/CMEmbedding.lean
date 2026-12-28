import Gross.Principal
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-! The four sign intervals certify the action at every complex place. -/

noncomputable section
namespace Gross.OcticField

open Polynomial
open scoped Classical ComplexConjugate
set_option autoImplicit false

def quartic (r : ℝ) := r^4 - 9*r^3 + 27*r^2 - 31*r + 11

def Q : ℂ[X] := X^4 - C 9*X^3 + C 27*X^2 - C 31*X + C 11

lemma at_real (r : ℝ) : Q.eval (r:ℂ) = (quartic r:ℂ) := by simp [Q,quartic]

set_option maxHeartbeats 600000 in
theorem real_roots {z : ℂ} (h : Q.eval z = 0) : conj z = z := by
  have hc : Continuous quartic := by unfold quartic; fun_prop
  obtain ⟨a,ha,had⟩ := intermediate_value_Ioo' (a := 0) (b := 1) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic 1) (quartic 0) by norm_num [quartic])
  obtain ⟨b,hb,hbd⟩ := intermediate_value_Ioo (a := 1) (b := 2) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic 1) (quartic 2) by norm_num [quartic])
  obtain ⟨c,hc',hcd⟩ := intermediate_value_Ioo' (a := 2) (b := 3) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic 3) (quartic 2) by norm_num [quartic])
  obtain ⟨d,hd,hdd⟩ := intermediate_value_Ioo (a := 3) (b := 5) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic 3) (quartic 5) by norm_num [quartic])
  have hab := ha.2.trans hb.1
  have hbc := hb.2.trans hc'.1
  have hcd' := hc'.2.trans hd.1
  by_contra hn
  have he (r : ℝ) : z ≠ (r:ℂ) := by intro e; apply hn; rw [e,Complex.conj_ofReal]
  have hh : Q = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ {z,↑a,↑b,↑c,↑d}
    · intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl|rfl|rfl|rfl <;> simp [h,at_real,had,hbd,hcd,hdd]
    · have hdq : Q.natDegree = 4 := by unfold Q; compute_degree!
      simp [hdq,he,hab.ne,hbc.ne,hcd'.ne,(hab.trans hbc).ne,(hbc.trans hcd').ne,
        (hab.trans (hbc.trans hcd')).ne]
  have h0 := congrArg (Polynomial.eval (0:ℂ)) hh
  norm_num [Q] at h0

theorem imaginary (σ : FieldK →ₐ[ℚ] ℂ) : conj (σ α) = -σ α := by
  have he := congrArg σ equation
  simp only [Residue.octic,map_add,map_mul,map_pow,map_ofNat,map_zero] at he
  have hz : Q.eval (-(σ α)^2) = 0 := by
    simp only [Q,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_C]
    linear_combination he
  have hc := real_roots hz
  rw [map_neg,map_pow,neg_inj,sq_eq_sq_iff_eq_or_eq_neg] at hc
  refine hc.resolve_left ?_
  intro h
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp h
  rw [hr] at he
  have hq : r^8 + 9*r^6 + 27*r^4 + 31*r^2 + 11 = 0 := by exact_mod_cast he
  exact (ne_of_gt (by positivity)) hq

theorem complex_action (σ : FieldK →ₐ[ℚ] ℂ) (x : FieldK) :
    σ (conjugate x) = conj (σ x) := by
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have he : σ.comp conjugate = c.comp σ := by
    apply AdjoinRoot.algHom_ext
    change σ (conjugate α) = conj (σ α)
    rw [negative,map_neg,imaginary]
  exact DFunLike.congr_fun he x

end Gross.OcticField
