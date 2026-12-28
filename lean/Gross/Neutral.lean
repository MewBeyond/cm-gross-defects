import Gross.Kernel

/-! Coefficients may come from arbitrarily many algebraic elements.
Only finite subfamilies require simultaneous valuation data. -/

noncomputable section
namespace Gross

open scoped Classical
set_option autoImplicit false

variable {I J S K : Type} [Field K] [CharZero K]

theorem extend_scalars {x : S → K} {y : J → K}
    (h : ∀ t : Set J, t.Finite →
      AlgebraicIndependent ℚ (Sum.elim x (fun i : t => y i))) :
    AlgebraicIndependent (IntermediateField.adjoin ℚ (Set.range y)) x := by
  suffices hp : AlgebraicIndependent ℚ (Sum.elim x y) from
    IntermediateField.algebraicIndependent_adjoin_iff.mpr
      (AlgebraicIndependent.sumElim_iff.mp hp).2
  apply algebraicIndependent_of_finite_type
  intro r hr
  let t := (Sum.inr : J → S ⊕ J) ⁻¹' r
  have ht : t.Finite := hr.preimage Sum.inr_injective.injOn
  let f : r → S ⊕ t := fun z =>
    match z with
    | ⟨.inl i,_⟩ => .inl i
    | ⟨.inr j,hj⟩ => .inr ⟨j,hj⟩
  have he (z : r) : Sum.map id Subtype.val (f z) = z.val := by
    rcases z with ⟨i|j,hz⟩ <;> rfl
  have hi : Function.Injective f := fun a b hab =>
    Subtype.ext ((he a).symm.trans ((congrArg _ hab).trans (he b)))
  have hf : (fun i : r => Sum.elim x y i) = (Sum.elim x (fun i : t => y i)) ∘ f := by
    funext z
    rcases z with ⟨i|j,hz⟩ <;> rfl
  rw [hf]
  exact (h t ht).comp f hi

variable {p : ℕ} [Fact p.Prime] [Fintype I] (L : Normalized p)

/-- A common number field for the entries and one finite set of
auxiliary logarithms. -/
structure Presentation (R : Matrix I I ℚ_[p]) (y : J → ℚ_[p]) where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  e : E →ₐ[ℚ] ℚ_[p]
  orbit : SignedOrbit I (Multiples E) (rationalPrime p E)
  a : J → Multiples E
  neutral : ∀ i, orbit.neutral (a i)
  main : R = regulator L e orbit
  aux : y = fieldLog L e ∘ a

theorem neutral_generic (H : WeakLogs L) (R : Matrix I I ℚ_[p]) (y : J → ℚ_[p])
    (hy : LinearIndependent ℚ y)
    (hr : ∀ t : Set J, t.Finite → Nonempty (Presentation L R (fun i : t => y i))) :
    Generic (IntermediateField.adjoin ℚ (Set.range y)) R := by
  apply extend_scalars
  intro t ht
  letI := ht.fintype
  obtain ⟨q⟩ := hr t ht
  letI := q.field
  letI := q.nf
  have hi := hy.comp ((↑) : t → J) Subtype.val_injective
  change LinearIndependent ℚ (fun i : t => y i) at hi
  have hi' : LinearIndependent ℚ (fieldLog L q.e ∘ q.a) := q.aux ▸ hi
  have hg := relative_generic L q.e q.orbit H (kernel L q.e) q.a q.neutral hi'
  have main : AlgebraicIndependent ℚ
      (Sum.elim (fun i : I × I => regulator L q.e q.orbit i.1 i.2)
        (fieldLog L q.e ∘ q.a)) := by
    apply AlgebraicIndependent.sumElim_iff.mpr
    refine ⟨H.independent _ (localValue q.e ∘ q.a) (fun i => local_ne q.e (q.a i))
      ?_ hi',IntermediateField.algebraicIndependent_adjoin_iff.mp hg⟩
    intro i
    exact (isAlgebraic_algHom_iff q.e q.e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)
  rw [← q.main,← q.aux] at main
  exact main

end Gross
