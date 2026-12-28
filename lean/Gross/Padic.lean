import Gross.Signs
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.NumberTheory.NumberField.Basic

/-!
The logarithm input, specialized to algebraic elements of the split
local field. No logarithm independence or reciprocity result is postulated
as a global constant.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {p : ℕ} [Fact p.Prime]
  {E I : Type} [Field E] [NumberField E]

/-- A normalized logarithm on the base local field. -/
structure Normalized (p : ℕ) [Fact p.Prime] where
  value : ℚ_[p] → ℚ_[p]
  mul : ∀ x y, x ≠ 0 → y ≠ 0 → value (x*y) = value x + value y
  at_p : value p = 0
  series : ∀ z : ℚ_[p], ‖z‖ < 1 →
    HasSum (fun n : ℕ => (-1:ℚ_[p])^n * z^(n+1) / ((n:ℚ_[p])+1)) (value (1+z))

/-- The precise fragment used from LG, Theorem 1.1. Both the arguments
and the scalar field of the conclusion are restricted here. -/
structure WeakLogs (L : Normalized p) : Prop where
  independent : ∀ (J : Type) [Fintype J] (a : J → ℚ_[p]),
    (∀ j, a j ≠ 0) → (∀ j, IsAlgebraic ℚ (a j)) →
    LinearIndependent ℚ (L.value ∘ a) → AlgebraicIndependent ℚ (L.value ∘ a)

abbrev Multiples (E : Type) [Field E] := Additive Eˣ

def rationalPrime (p : ℕ) [Fact p.Prime] (E : Type) [Field E] [NumberField E] :
    Multiples E :=
  Additive.ofMul (Units.mk0 (p:E) (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))

variable (L : Normalized p) (e : E →ₐ[ℚ] ℚ_[p])

def localValue (u : Multiples E) : ℚ_[p] := e (u.toMul : E)

lemma local_ne (u : Multiples E) : localValue e u ≠ 0 :=
  fun h => u.toMul.ne_zero (e.injective (h.trans (map_zero e).symm))

def fieldLog : Multiples E →+ ℚ_[p] where
  toFun u := L.value (localValue e u)
  map_zero' := by
    have h := L.mul 1 1 one_ne_zero one_ne_zero
    rw [one_mul] at h
    change L.value (e 1) = 0
    rw [map_one]
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  map_add' u v := by
    change L.value (e ((u.toMul:E) * (v.toMul:E))) = _
    rw [map_mul]
    exact L.mul _ _ (local_ne e u) (local_ne e v)

variable (O : SignedOrbit I (Multiples E) (rationalPrime p E))

/-- Use a common ideal exponent. The valuation coordinate is scaled by
this same exponent at every place. -/
def regulator : Matrix I I ℚ_[p] :=
  Matrix.of fun i j => fieldLog L e (O.atom (i,j))

theorem log_generic [Fintype I] (H : WeakLogs L)
    (h : PowerKernel (rationalPrime p E) (fieldLog L e)) :
    Generic ℚ (regulator L e O) := by
  apply H.independent (I × I) (localValue e ∘ O.atom) (fun j => local_ne e (O.atom j))
  · intro j
    exact (isAlgebraic_algHom_iff e e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  · exact O.linear h

theorem log_profile [Fintype I] (H : WeakLogs L)
    (h : PowerKernel (rationalPrime p E) (fieldLog L e))
    (x : I → ℚ_[p]) (hx : x ≠ 0) : Profile ℚ (regulator L e O) x :=
  profile (log_generic L e O H h) x hx

/-- The independence is relative to the ordinary unit logarithms.
Choose a rational basis of their span from a generating list. -/
def unitField {J : Type} (a : J → Multiples E) :=
  IntermediateField.adjoin ℚ (Set.range (fieldLog L e ∘ a))

theorem relative_generic [Fintype I] (H : WeakLogs L)
    (h : PowerKernel (rationalPrime p E) (fieldLog L e))
    {J : Type} [Fintype J] (a : J → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog L e ∘ a)) :
    Generic (unitField L e a) (regulator L e O) := by
  have hr := O.relative h a ha hi
  let b := Sum.elim O.atom a
  have hboth : AlgebraicIndependent ℚ (fieldLog L e ∘ b) :=
    H.independent _ (localValue e ∘ b) (fun j => local_ne e (b j)) (fun _ =>
      (isAlgebraic_algHom_iff e e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)) hr
  have he : fieldLog L e ∘ b = Sum.elim (fieldLog L e ∘ O.atom) (fieldLog L e ∘ a) := by
    funext j
    cases j <;> rfl
  rw [he,AlgebraicIndependent.sumElim_iff] at hboth
  exact IntermediateField.algebraicIndependent_adjoin_iff.mpr hboth.2

theorem relative_profile [Fintype I] (H : WeakLogs L)
    (h : PowerKernel (rationalPrime p E) (fieldLog L e))
    {J : Type} [Fintype J] (a : J → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog L e ∘ a)) (x : I → ℚ_[p]) (hx : x ≠ 0) :
    Profile (unitField L e a) (regulator L e O) x :=
  profile (relative_generic L e O H h a ha hi) x hx

end Gross
