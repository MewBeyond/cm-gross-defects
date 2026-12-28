import Gross.TwinEmbedding
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp

/-! The four sign intervals certify the action at every complex place. -/

noncomputable section
namespace Gross.Twin

open Polynomial
open scoped Classical ComplexConjugate
set_option autoImplicit false

def quartic (r : ℝ) := r^4 - 21*r^3 + 150*r^2 - 417*r + 388

def Q : ℂ[X] := X^4 - C 21*X^3 + C 150*X^2 - C 417*X + C 388

lemma at_real (r : ℝ) : Q.eval (r:ℂ) = (quartic r:ℂ) := by simp [Q,quartic]

set_option maxHeartbeats 600000 in
theorem real_roots {z : ℂ} (h : Q.eval z = 0) : conj z = z := by
  have hc : Continuous quartic := by unfold quartic; fun_prop
  obtain ⟨a,ha,had⟩ := intermediate_value_Ioo' (a := 2) (b := 5/2) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic (5/2)) (quartic 2) by norm_num [quartic])
  obtain ⟨b,hb,hbd⟩ := intermediate_value_Ioo (a := 5/2) (b := 3) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic (5/2)) (quartic 3) by norm_num [quartic])
  obtain ⟨c,hc',hcd⟩ := intermediate_value_Ioo' (a := 3) (b := 8) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic 8) (quartic 3) by norm_num [quartic])
  obtain ⟨d,hd,hdd⟩ := intermediate_value_Ioo (a := 8) (b := 9) (by norm_num)
    hc.continuousOn (show 0 ∈ Set.Ioo (quartic 8) (quartic 9) by norm_num [quartic])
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

variable (s : Bool)

lemma real_theta (σ : K s →ₐ[ℚ] ℂ) : conj (σ (theta s)) = σ (theta s) := by
  have he := congrArg σ (theta_zero s)
  simp only [quart,map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at he
  apply real_roots
  simpa only [Q,eval_add,eval_sub,eval_mul,eval_pow,eval_C,eval_X] using he

lemma nonreal (σ : K s →ₐ[ℚ] ℂ) : conj (σ (gen s)) ≠ σ (gen s) := by
  intro h
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp h
  have he := congrArg σ (equation s)
  have bad : octic s r = 0 := by
    cases s <;> simp only [octic,Bool.false_eq_true,if_true,if_false,map_add,map_mul,
      map_pow,map_ofNat,map_zero,hr] at he <;> exact_mod_cast he
  cases s <;> simp only [octic,Bool.false_eq_true,if_true,if_false] at bad <;>
    exact (ne_of_gt (by positivity)) bad

lemma imaginary (σ : K s →ₐ[ℚ] ℂ) : conj (σ (gen s)) = -σ (gen s) := by
  have he : conj (σ (gen s)) ^ 2 = σ (gen s) ^ 2 := by
    rw [← map_pow,← map_pow,gen_square]
    have hr := real_theta s σ
    cases s <;> simp [rad,map_ofNat] at hr ⊢ <;> rw [hr]
  exact (sq_eq_sq_iff_eq_or_eq_neg.mp he).resolve_left (nonreal s σ)

theorem complex_action (σ : K s →ₐ[ℚ] ℂ) (x : K s) :
    σ (bar s x) = conj (σ x) := by
  let c : ℂ →ₐ[ℚ] ℂ := (starRingEnd ℂ).toRatAlgHom
  have he : σ.comp (bar s) = c.comp σ := by
    apply AdjoinRoot.algHom_ext
    change σ (bar s (gen s)) = conj (σ (gen s))
    rw [negative,map_neg,imaginary]
  exact DFunLike.congr_fun he x

end Gross.Twin
