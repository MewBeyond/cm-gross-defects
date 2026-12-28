import Gross.Infinitesimal
import Gross.Cost
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

/-! Arbitrary velocities of independent entries come from an algebraic derivation. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open MvPolynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {K F I : Type} [Field K] [Field F] [Algebra F K] {x : I → K}

theorem on_polynomials (h : AlgebraicIndependent F x) (w : I → K) :
    ∃ g : Algebra.adjoin F (Set.range x) →+* Jet K,
      (∀ a, (g a).fst = (a : K)) ∧
      ∀ i, (g (h.aevalEquiv (X i))).snd = w i := by
  let t : I → Jet K := fun i => (x i,w i)
  let g := (aeval t).comp h.repr
  have e : (TrivSqZeroExt.fstHom F K K).comp (aeval t) = aeval x := by
    ext i
    simp only [AlgHom.comp_apply,aeval_X]
    rfl
  refine ⟨g.toRingHom,fun a => ?_,fun i => ?_⟩
  · exact (DFunLike.congr_fun e (h.repr a)).trans (h.aeval_repr a)
  · change ((aeval t) (h.aevalEquiv.symm (h.aevalEquiv (X i)))).snd = _
    rw [AlgEquiv.symm_apply_apply,aeval_X]
    rfl

theorem on_field (h : AlgebraicIndependent F x) (w : I → K) :
    ∃ g : IntermediateField.adjoin F (Set.range x) →+* Jet K,
      (∀ a, (g a).fst = (a : K)) ∧
      ∀ i, ∃ a, (a : ↥(IntermediateField.adjoin F (Set.range x))).val = x i ∧
        (g a).snd = w i := by
  let A := Algebra.adjoin F (Set.range x)
  let L := IntermediateField.adjoin F (Set.range x)
  obtain ⟨g,hg,hw⟩ := on_polynomials h w
  have hunit (a : nonZeroDivisors A) : IsUnit (g a) := by
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst,hg,isUnit_iff_ne_zero]
    exact fun e => nonZeroDivisors.coe_ne_zero a (Subtype.ext e)
  let f : L →+* Jet K := IsLocalization.lift hunit
  have hf (a : A) : f (algebraMap A L a) = g a := IsLocalization.lift_eq hunit a
  have he : (first K).comp f = algebraMap L K := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    apply RingHom.ext
    intro a
    change (f (algebraMap A L a)).fst = (a : K)
    rw [hf,hg]
  refine ⟨f,fun a => DFunLike.congr_fun he a,fun i => ?_⟩
  refine ⟨algebraMap A L (h.aevalEquiv (X i)),?_,by rw [hf]; exact hw i⟩
  change algebraMap A K (h.aevalEquiv (X i)) = _
  exact (h.algebraMap_aevalEquiv _).trans (aeval_X _ _)

/-- No continuity is required of this homomorphism. -/
theorem velocity [CharZero K] (h : AlgebraicIndependent F x) (w : I → K) :
    ∃ g : K →+* Jet K, (∀ a, (g a).fst = a) ∧ ∀ i, (g (x i)).snd = w i := by
  obtain ⟨T,ht,hT⟩ := exists_isTranscendenceBasis_superset h.to_subtype_range
  let z : T → K := Subtype.val
  let w' : T → K := fun i => Function.extend x w 0 i.val
  haveI := hT.isAlgebraic_field
  obtain ⟨f,hf,hw⟩ := on_field hT.1 w'
  obtain ⟨g,hg,hg'⟩ := lift_jet f hf
  refine ⟨g,hg,fun i => ?_⟩
  let j : T := ⟨x i,ht (Set.mem_range_self _)⟩
  obtain ⟨a,ha,he⟩ := hw j
  have hx : x i = algebraMap (IntermediateField.adjoin F (Set.range z)) K a := ha.symm
  rw [hx,hg',he]
  exact h.injective.extend_apply w 0 i

end Gross.Spectrum
