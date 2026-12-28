import Gross.Padic
import Gross.Characters
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Specialization of the ordinary real regulator to the local unit
matrix. The augmented last row is evaluation in one coordinate. -/

noncomputable section
namespace Gross

open Matrix MvPolynomial
set_option autoImplicit false

variable {T I J : Type} [Fintype I] [DecidableEq I]
  {p : ℕ} [Fact p.Prime]

/-- The same polynomial matrix gives, at the indicated specializations,
the augmented local equations and a nonsingular real matrix. -/
structure RealRegulator (u : T → ℚ_[p])
    (U : (I → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])) where
  index : I
  rows : I ≃ Option J
  entries : Matrix I I (MvPolynomial T ℚ)
  arch : T → ℝ
  real_det : ((aeval arch).mapMatrix entries).det ≠ 0
  equations : ∀ s : I → ℚ_[p], ((aeval u).mapMatrix entries) *ᵥ s =
    fun i => (rows i).elim (s index) (U s)

theorem RealRegulator.transfer {u : T → ℚ_[p]}
    {U : (I → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])}
    (D : RealRegulator u U) (h : AlgebraicIndependent ℚ u)
    (hn : ∀ a, U (fun _ => a) = 0) : PlusRank U := by
  have hp : D.entries.det ≠ 0 := by
    intro he
    exact D.real_det (by rw [← AlgHom.map_det,he,map_zero])
  have hd : ((aeval u).mapMatrix D.entries).det ≠ 0 := by
    rw [← AlgHom.map_det]
    exact (map_ne_zero_iff _ (algebraicIndependent_iff_injective_aeval.mp h)).mpr hp
  have hi := mulVec_injective_iff_isUnit.mpr
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hd))
  intro s hs
  have hc : s = fun _ => s D.index := hi (by rw [D.equations,D.equations,hs,hn])
  exact ⟨_,fun i => congrFun hc i⟩

variable {E : Type} [Field E] [NumberField E] [Fintype T]

theorem plus_transfer (L : Normalized p) (e : E →ₐ[ℚ] ℚ_[p]) (H : WeakLogs L)
    (a : T → Multiples E) (ha : LinearIndependent ℚ (fieldLog L e ∘ a))
    {U : (I → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])}
    (D : RealRegulator (fieldLog L e ∘ a) U)
    (hn : ∀ t, U (fun _ => t) = 0) : PlusRank U := by
  refine D.transfer (H.independent T (localValue e ∘ a)
    (fun j => local_ne e (a j)) ?_ ha) hn
  intro j
  exact (isAlgebraic_algHom_iff e e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)

end Gross
