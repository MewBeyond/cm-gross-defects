import Mathlib.RingTheory.Trace.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-! A root-of-unity criterion from traces of the powers against
a basis. The integrality test may use different arguments at the
finite places and is kept separate. -/

noncomputable section
namespace Gross.TraceTest

open Module LinearMap
open scoped Classical
set_option autoImplicit false

variable {E : Type} [Field E] [CharZero E] [FiniteDimensional ℚ E] (powers : PowerBasis ℚ E)

lemma detect {x y : E} (h : ∀ i : Fin powers.dim, Algebra.trace ℚ E (x * powers.basis i) =
    Algebra.trace ℚ E (y * powers.basis i)) : x = y := by
  apply ((Algebra.traceForm ℚ E).toDual (traceForm_nondegenerate ℚ E)).injective
  apply powers.basis.ext
  intro i
  exact h i

def heightBound (i : Fin powers.dim) : ℝ := ∑ σ : E →ₐ[ℚ] ℂ, ‖σ (powers.basis i)‖

def interval (i : Fin powers.dim) := Finset.Icc (-⌈heightBound powers i⌉) ⌈heightBound powers i⌉

lemma bounded {x : E} (hx : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ = 1) (i : Fin powers.dim) {a : ℤ}
    (ha : (a:ℚ) = Algebra.trace ℚ E (x * powers.basis i)) :
    a ∈ interval powers i := by
  have he : ‖(a:ℂ)‖ ≤ heightBound powers i := by
    have hm := congrArg (algebraMap ℚ ℂ) ha
    rw [map_intCast,trace_eq_sum_embeddings] at hm
    rw [hm]
    refine (norm_sum_le _ _).trans ?_
    simp only [heightBound,map_mul,norm_mul,hx,one_mul,le_refl]
  rw [interval,Finset.mem_Icc,← abs_le,← Int.cast_le (R := ℝ),Int.cast_abs]
  rw [Complex.norm_intCast] at he
  exact he.trans (Int.le_ceil _)

omit [CharZero E] [FiniteDimensional ℚ E] in
lemma repeat_power {x : E} (hx : x ≠ 0) {m n : ℕ} (h : m < n)
    (he : x^m = x^n) : ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  refine ⟨n-m,Nat.sub_pos_of_lt h,?_⟩
  apply mul_left_cancel₀ (pow_ne_zero m hx)
  rw [← pow_add,Nat.add_sub_of_le h.le,mul_one,he]

theorem finite_order {x : E} (hx : x ≠ 0)
    (hc : ∀ σ : E →ₐ[ℚ] ℂ, ‖σ x‖ = 1)
    (ht : ∀ (n : ℕ) (i : Fin powers.dim),
      ∃ a : ℤ, (a:ℚ) = Algebra.trace ℚ E (x^n * powers.basis i)) :
    ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  let f : ℕ → (i : Fin powers.dim) → ↥(interval powers i) := fun n i =>
    ⟨(ht n i).choose,bounded powers (fun σ => by rw [map_pow,norm_pow,hc,one_pow])
      i (ht n i).choose_spec⟩
  obtain ⟨m,n,hmn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hh : x^m = x^n := by
    apply detect powers
    intro i
    rw [← (ht m i).choose_spec,← (ht n i).choose_spec]
    exact congrArg Int.cast (congrArg Subtype.val (congrFun he i))
  rcases hmn.lt_or_gt with h'|h'
  · exact repeat_power hx h' hh
  · exact repeat_power hx h' hh.symm

end Gross.TraceTest
