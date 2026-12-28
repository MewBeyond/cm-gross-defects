import Gross.ExpBounds

/-! Consequences of the numerical hypothesis for both logarithm fields in D. -/

noncomputable section
namespace Gross.Exponential

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p : ℕ} [Fact p.Prime] {I : Type} [Fintype I]
    (L : Normalized p) (H : Schanuel L)

include H

theorem ordinary_units {E : Type} [Field E] [NumberField E]
    (e : E →ₐ[ℚ] ℚ_[p]) (O : SignedOrbit I (Multiples E) (rationalPrime p E))
    {J : Type} [Fintype J] (a : J → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog L e ∘ a)) :
    ∀ x ≠ 0, Bounds L (unitField L e a) (regulator L e O) x := by
  have ht (u : Multiples E) : IsAlgebraic ℚ (localValue e u) :=
    (isAlgebraic_algHom_iff e e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  refine bounds H (b := fieldLog L e ∘ a) ?_ ?_
    (relative_generic L e O H.weak (kernel L e) a ha hi)
  · exact fun j => ⟨_,local_ne e (a j),ht _,rfl⟩
  · exact fun i => ⟨_,local_ne e (O.atom i),ht _,rfl⟩

theorem smaller [DecidableEq I] {R : Matrix I I ℚ_[p]} {B : Set ℚ_[p]}
    (D : Degree.Presented L R B) :
    ∀ x ≠ 0, Bounds L (Degree.base L (Fintype.card I) B) R x := by
  refine bounds H (b := Degree.values L (Fintype.card I) B) ?_ ?_
    (Degree.low_generic H.weak D)
  · exact fun i => ⟨i.val,i.property.1,i.property.2.1,rfl⟩
  · obtain ⟨q⟩ := D Empty (fun j => Empty.elim j)
    letI := q.field
    letI := q.nf
    intro i
    exact ⟨_,local_ne q.e (q.a i),
      (isAlgebraic_algHom_iff q.e q.e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _),
      (q.realize i).symm⟩

end Gross.Exponential
