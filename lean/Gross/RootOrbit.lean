import Gross.RootAction
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Algebra.MvPolynomial.Equiv

/-! Degree bounds from orbits in an algebraically closed ambient field. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable [IsAlgClosed K]

omit [CharZero K] in
lemma lift_base {R : Type} [Field R] [Algebra R K] (τ : R ≃+* R) :
    ∃ σ : K ≃+* K, ∀ a : R, σ (algebraMap R K a) = algebraMap R K (τ a) := by
  obtain ⟨I,v,h⟩ := exists_isTranscendenceBasis' R K
  let A := Algebra.adjoin R (Set.range v)
  letI := basis_closure h
  let f : A ≃+* A :=
    h.1.aevalEquiv.symm.toRingEquiv.trans
      ((MvPolynomial.mapEquiv I τ).trans h.1.aevalEquiv.toRingEquiv)
  let σ := IsAlgClosure.equivOfEquiv K K f
  have ev (x : A) : σ (algebraMap A K x) = algebraMap A K (f x) :=
    IsAlgClosure.equivOfEquiv_algebraMap K K f x
  refine ⟨σ,?_⟩
  intro a
  have he := ev (h.1.aevalEquiv (MvPolynomial.C a))
  have hf (w : MvPolynomial I R) :
      f (h.1.aevalEquiv w) = h.1.aevalEquiv (MvPolynomial.map τ.toRingHom w) := by
    change h.1.aevalEquiv (MvPolynomial.map τ.toRingHom
      (h.1.aevalEquiv.symm (h.1.aevalEquiv w))) = _
    rw [AlgEquiv.symm_apply_apply]
  rw [hf] at he
  simpa [A] using he

open Polynomial

variable {E : IntermediateField ℚ K} {x y : K}

lemma lift_root (ha : IsAlgebraic E x) (hy : aeval y (minpoly E x) = 0) :
    ∃ σ : K ≃+* K, Over E σ ∧ σ x = y := by
  let A := algebraicClosure E K
  let u : A := ⟨x,mem_algebraicClosure_iff.mpr ha⟩
  let v : A := ⟨y,mem_algebraicClosure_iff.mpr
    ⟨minpoly E x,minpoly.ne_zero ha.isIntegral,hy⟩⟩
  have hz : aeval v (minpoly E u) = 0 := by
    let f := IsScalarTower.toAlgHom E A K
    have hf : f (aeval v (minpoly E u)) = 0 := by
      rw [← aeval_algHom_apply f,← minpoly.algHom_eq f f.injective]
      exact hy
    exact f.injective (hf.trans (map_zero f).symm)
  obtain ⟨τ,ht⟩ := minpoly.exists_algEquiv_of_root' (Algebra.IsAlgebraic.isAlgebraic u) hz
  obtain ⟨σ,he⟩ := lift_base (K := K) τ.toRingEquiv
  refine ⟨σ,?_,?_⟩
  · intro a h
    have e := he (algebraMap E A ⟨a,h⟩)
    change σ a = algebraMap A K (τ (algebraMap E A ⟨a,h⟩)) at e
    rw [τ.commutes] at e
    exact e
  have e := he u
  change σ x = algebraMap A K (τ u) at e
  rw [ht] at e
  exact e

lemma orbit_degree (ha : IsAlgebraic E x) (s : Finset K)
    (h : ∀ σ, Over E σ → σ x ∈ s) :
    (minpoly E x).natDegree ≤ s.card := by
  have hs := (minpoly.irreducible ha.isIntegral).separable
  rw [← card_rootSet_eq_natDegree hs (IsAlgClosed.splits_codomain (k := K) _)]
  have hi (a : (minpoly E x).rootSet K) : a.val ∈ s := by
    obtain ⟨σ,hσ,e⟩ := lift_root ha (aeval_eq_zero_of_mem_rootSet a.property)
    exact e ▸ h σ hσ
  let f : (minpoly E x).rootSet K → s := fun a => ⟨a.val,hi a⟩
  have hf : Function.Injective f := fun _ _ e => Subtype.ext (congrArg (fun z : s => z.val) e)
  exact (Fintype.card_le_of_injective f hf).trans (Fintype.card_coe s).le

lemma fixed_over (ha : IsAlgebraic E x) (h : ∀ σ, Over E σ → σ x = x) :
    x ∈ E := by
  have hd := orbit_degree ha {x} (fun σ hσ => Finset.mem_singleton.mpr (h σ hσ))
  rw [Finset.card_singleton] at hd
  have hl := minpoly.natDegree_pos ha.isIntegral
  obtain ⟨a,he⟩ := (minpoly.natDegree_eq_one_iff (A := E) (x := x)).mp (by omega)
  exact he ▸ a.property

end Gross.LogTower
