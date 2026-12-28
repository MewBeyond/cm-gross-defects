import Mathlib.RingTheory.Etale.Field
import Mathlib.Algebra.TrivSqZeroExt

/-! Lifting a first-order perturbation along a separable field extension. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

variable {K L B : Type} [Field K] [Field L] [CommRing B]

theorem lift_square [Algebra L K] [Algebra.IsSeparable L K]
    (f : K →+* B) (g : B →+* K) (u : L →+* B)
    (hf : ∀ x, g (f x) = x) (hu : ∀ x, g (u x) = algebraMap L K x)
    (hg : RingHom.ker g ^ 2 = ⊥) :
    ∃ D : K →+* B, (∀ x, g (D x) = x) ∧ ∀ x, D (algebraMap L K x) = u x := by
  letI := u.toAlgebra
  let I := RingHom.ker g
  have he (b a : B) : Ideal.Quotient.mk I b = Ideal.Quotient.mk I a ↔ g b = g a := by
    rw [Ideal.Quotient.eq,RingHom.mem_ker,map_sub,sub_eq_zero]
  let h : K →ₐ[L] B ⧸ I :=
    { ((Ideal.Quotient.mk I).comp f) with
      commutes' := fun x => (he _ (u x)).mpr ((hf _).trans (hu x).symm) }
  haveI := Algebra.FormallyEtale.of_isSeparable L K
  obtain ⟨D,hD⟩ :=
    (Algebra.FormallyEtale.comp_bijective (R := L) (A := K) I hg).surjective h
  refine ⟨D.toRingHom,fun x => ?_,D.commutes⟩
  have hi : Ideal.Quotient.mk I (D x) = Ideal.Quotient.mk I (f x) :=
    DFunLike.congr_fun hD x
  exact ((he _ _).mp hi).trans (hf x)

abbrev Jet (K : Type) [Field K] := TrivSqZeroExt K K

def first (K : Type) [Field K] : Jet K →+* K :=
  (TrivSqZeroExt.fstHom K K K).toRingHom

lemma first_sq (K : Type) [Field K] : RingHom.ker (first K) ^ 2 = ⊥ := by
  rw [sq,eq_bot_iff]
  apply Ideal.mul_le.mpr
  intro a ha b hb
  have hx : a.fst = 0 := ha
  have hy : b.fst = 0 := hb
  rw [Ideal.mem_bot]
  have h (x : Jet K) (e : x.fst = 0) : x = TrivSqZeroExt.inr x.snd :=
    TrivSqZeroExt.ext e rfl
  rw [h a hx,h b hy,TrivSqZeroExt.inr_mul_inr]

lemma lift_jet [Algebra L K] [Algebra.IsSeparable L K] (u : L →+* Jet K)
    (hu : ∀ x, (u x).fst = algebraMap L K x) :
    ∃ D : K →+* Jet K, (∀ x, (D x).fst = x) ∧
      ∀ x, D (algebraMap L K x) = u x :=
  lift_square (TrivSqZeroExt.inlHom K K) (first K) u (fun _ => rfl) hu (first_sq K)

end Gross.Spectrum
