import Gross.TowerState
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! Homogeneity over a field for single transcendental elements. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

section Basis

open MvPolynomial
variable {R I J : Type} [Field R] [Algebra R K] [IsAlgClosed K]

omit [CharZero K] in
lemma basis_closure {v : I → K} (h : IsTranscendenceBasis R v) :
    IsAlgClosure (Algebra.adjoin R (Set.range v)) K where
  isAlgClosed := inferInstance
  isAlgebraic := h.isAlgebraic

omit [CharZero K] in
lemma basis_change {v : I → K} {w : J → K}
    (hv : IsTranscendenceBasis R v) (hw : IsTranscendenceBasis R w)
    (e : I ≃ J) :
    ∃ σ : K ≃+* K, (∀ c : R, σ (algebraMap R K c) = algebraMap R K c) ∧
      ∀ i, σ (v i) = w (e i) := by
  let P := Algebra.adjoin R (Set.range v)
  let Q := Algebra.adjoin R (Set.range w)
  letI := basis_closure hv
  letI := basis_closure hw
  let f : P ≃ₐ[R] Q :=
    hv.1.aevalEquiv.symm.trans ((renameEquiv R e).trans hw.1.aevalEquiv)
  let σ := IsAlgClosure.equivOfEquiv K K f.toRingEquiv
  have eval (a : P) : σ (algebraMap P K a) = algebraMap Q K (f a) :=
    IsAlgClosure.equivOfEquiv_algebraMap K K f.toRingEquiv a
  refine ⟨σ,?_,?_⟩
  · intro c
    have he := eval (algebraMap R P c)
    rw [f.commutes] at he
    exact he
  · intro i
    have he := eval (hv.1.aevalEquiv (X i))
    dsimp [f,P,Q] at he
    simpa using he

omit [CharZero K] [IsAlgClosed K] in
lemma through {u : K} (hu : Transcendental R u) :
    ∃ t : Set K, u ∈ t ∧ IsTranscendenceBasis R (Subtype.val : t → K) := by
  have ha : AlgebraicIndepOn R id ({u} : Set K) :=
    (algebraicIndependent_singleton_iff (⟨u,rfl⟩ : ({u} : Set K))).mpr hu
  obtain ⟨t,ht,hb⟩ := exists_isTranscendenceBasis_superset ha
  exact ⟨t,ht rfl,hb⟩

omit [CharZero K] in
theorem conjugate_transcendentals {u v : K} (hu : Transcendental R u) (hv : Transcendental R v) :
    ∃ σ : K ≃+* K, (∀ c : R, σ (algebraMap R K c) = algebraMap R K c) ∧ σ u = v := by
  obtain ⟨s,hs,h⟩ := through hu
  obtain ⟨t,ht,g⟩ := through hv
  obtain ⟨e⟩ := Cardinal.eq.mp (h.cardinalMk_eq g)
  let a : s := ⟨u,hs⟩
  let b : t := ⟨v,ht⟩
  obtain ⟨σ,hσ,he⟩ := basis_change h g (e.trans (Equiv.swap (e a) b))
  have ez := he a
  rw [Equiv.trans_apply,Equiv.swap_apply_left] at ez
  exact ⟨σ,hσ,ez⟩

end Basis

end Gross.LogTower
