import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.Tactic.Ring

/-!
Polynomial perturbations of the identity. The variable ideal detects
the first nonzero part even without any grading API. We also prove
the specialization to a prescribed independent tuple.
-/

noncomputable section
namespace Gross
namespace Change

open MvPolynomial
open scoped Classical
set_option autoImplicit false

variable {F S : Type} [Field F]

def origin (S F : Type) [Field F] : Ideal (MvPolynomial S F) :=
  Ideal.span (Set.range X)

lemma var (i : S) : X i ∈ origin S F := Ideal.subset_span (Set.mem_range_self i)

/-- Replace each variable by t times itself. -/
def radial : MvPolynomial S F →+* Polynomial (MvPolynomial S F) :=
  eval₂Hom (Polynomial.C.comp C) fun i => Polynomial.X * Polynomial.C (X i)

lemma back (p : MvPolynomial S F) : Polynomial.eval 1 (radial p) = p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [radial]
  | add p q hp hq => rw [map_add, Polynomial.eval_add,hp,hq]
  | mul_X p i hp =>
    rw [map_mul,Polynomial.eval_mul,hp]
    simp [radial]

theorem separated (p : MvPolynomial S F) (h : ∀ n : ℕ, p ∈ origin S F ^ n) : p = 0 := by
  let I := origin S F
  let J := Ideal.span ({Polynomial.X} : Set (Polynomial (MvPolynomial S F)))
  have hm : Ideal.map radial I ≤ J := by
    apply Ideal.map_le_iff_le_comap.mpr
    apply Ideal.span_le.mpr
    rintro _ ⟨i,rfl⟩
    change radial (X i) ∈ J
    unfold J
    rw [Ideal.mem_span_singleton]
    simp [radial]
  have hz : radial p = 0 := by
    apply Polynomial.ext
    intro n
    have hv : radial p ∈ J^(n+1) := by
      have hh := Ideal.mem_map_of_mem radial (h (n+1))
      rw [Ideal.map_pow] at hh
      exact (Ideal.pow_right_mono hm _) hh
    unfold J at hv
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hv
    rw [Polynomial.coeff_zero]
    exact Polynomial.X_pow_dvd_iff.mp hv _ (Nat.lt_succ_self _)
  rw [← back p,hz,Polynomial.eval_zero]

variable (f : MvPolynomial S F →ₐ[F] MvPolynomial S F)
    (hf : ∀ i, f (X i) - X i ∈ origin S F ^ 2)

include hf

lemma diff (p : MvPolynomial S F) : f p - p ∈ origin S F := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [show f (C a) = C a from f.commutes a,sub_self]
    exact (origin S F).zero_mem
  | add p q hp hq =>
    rw [map_add,add_sub_add_comm]
    exact (origin S F).add_mem hp hq
  | mul_X p i _ =>
    rw [map_mul]
    have hi := (origin S F).add_mem (Ideal.pow_le_self (by decide) (hf i)) (var i)
    rw [sub_add_cancel] at hi
    exact (origin S F).sub_mem (Ideal.mul_mem_left _ _ hi) (Ideal.mul_mem_left _ _ (var i))

lemma first {p : MvPolynomial S F} (hp : p ∈ origin S F) :
    f p - p ∈ origin S F ^ 2 := by
  change p ∈ Submodule.span (MvPolynomial S F) (Set.range X) at hp
  induction hp using Submodule.span_induction with
  | mem p hp =>
    obtain ⟨i,rfl⟩ := hp
    exact hf i
  | zero => simp
  | add p q _ _ hp hq =>
    rw [map_add,add_sub_add_comm]
    exact (origin S F ^ 2).add_mem hp hq
  | smul a p hp ih =>
    rw [smul_eq_mul,map_mul,show f a * f p - a * p =
      f a * (f p-p) + (f a-a)*p by ring]
    apply (origin S F ^ 2).add_mem (Ideal.mul_mem_left _ _ ih)
    rw [sq]
    exact Ideal.mul_mem_mul (diff f hf a) hp

lemma higher (n : ℕ) (p : MvPolynomial S F) (hp : p ∈ origin S F ^ n) :
    f p - p ∈ origin S F ^ (n+1) := by
  induction n generalizing p with
  | zero => simpa using diff f hf p
  | succ n ih =>
    rw [pow_succ] at hp
    refine Submodule.mul_induction_on hp ?_ ?_
    · intro a ha b hb
      have hm : f b ∈ origin S F := by
        simpa using (origin S F).add_mem (diff f hf b) hb
      rw [map_mul,show f a * f b - a * b = (f a-a)*f b + a*(f b-b) by ring]
      apply (origin S F ^ (n+1+1)).add_mem
      · rw [pow_succ]
        exact Ideal.mul_mem_mul (ih _ ha) hm
      · rw [Nat.add_assoc,pow_add]
        exact Ideal.mul_mem_mul ha (first f hf hb)
    · intro a b ha hb
      rw [map_add,add_sub_add_comm]
      exact (origin S F ^ (n+1+1)).add_mem ha hb

theorem injective : Function.Injective f := by
  refine (injective_iff_map_eq_zero f).mpr ?_
  intro p he
  apply separated
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h := higher f hf n p ih
    simpa [he] using h

omit hf

theorem independent (c : S → F) (q : S → MvPolynomial S F)
    (h : ∀ i, q i ∈ origin S F ^ 2) :
    AlgebraicIndependent F (fun i => C (c i) + X i + q i) := by
  let u := aeval (R := F) (fun i => X i + q i)
  let v := aeval (R := F) (fun i => C (c i) + X i)
  let w := aeval (R := F) (fun i => X i - C (c i))
  have hv : Function.LeftInverse w v := by
    have he : w.comp v = AlgHom.id F _ := by
      ext i
      simp [v,w,algebraMap_eq]
    exact fun p => AlgHom.congr_fun he p
  have hu : Function.Injective u := injective u fun i => by simpa [u] using h i
  have he : u.comp v = aeval (fun i => C (c i) + X i + q i) := by
    ext i
    simp [u,v,algebraMap_eq,add_assoc]
  rw [algebraicIndependent_iff_injective_aeval,← he]
  exact hu.comp hv.injective

variable {K : Type} [Field K] [Algebra F K] [IsAlgClosed K]

/-- Specialize a full independent family of polynomials to any given
independent tuple, preserving every nonvanishing polynomial. -/
theorem specialize [Finite S] (u : S → MvPolynomial S F) (x : S → K)
    (hu : AlgebraicIndependent F u) (hx : AlgebraicIndependent F x) :
    ∃ g : MvPolynomial S F →+* K, Function.Injective g ∧ ∀ i, g (u i) = x i := by
  let R := Algebra.adjoin F (Set.range u)
  let e : R →ₐ[F] K := (aeval x).comp hu.repr
  have he : Function.Injective e :=
    (algebraicIndependent_iff_injective_aeval.mp hx).comp hu.aevalEquiv.symm.injective
  letI : Algebra R K := e.toRingHom.toAlgebra
  have hi : Function.Injective (algebraMap R K) := he
  letI : NoZeroSMulDivisors R K := NoZeroSMulDivisors.iff_algebraMap_injective.mpr hi
  letI : NoZeroSMulDivisors R (MvPolynomial S F) :=
    NoZeroSMulDivisors.iff_algebraMap_injective.mpr Subtype.val_injective
  have ht := hu.isTranscendenceBasis_of_trdeg_le_of_finite
    (by rw [MvPolynomial.trdeg_of_isDomain,Cardinal.lift_id])
  letI : Algebra.IsAlgebraic R (MvPolynomial S F) := ht.isAlgebraic
  let g : MvPolynomial S F →ₐ[R] K := IsAlgClosed.lift
  refine ⟨g.toRingHom,?_,?_⟩
  · change Function.Injective g
    refine (injective_iff_map_eq_zero g).mpr ?_
    intro p hp
    by_contra hn
    obtain ⟨r,hr,hd⟩ := (Algebra.IsAlgebraic.isAlgebraic (R := R) p).exists_nonzero_dvd
      (mem_nonZeroDivisors_of_ne_zero hn)
    have h := map_dvd g hd
    rw [hp,zero_dvd_iff,g.commutes] at h
    exact hr (hi (h.trans (map_zero _).symm))
  · intro i
    have h := g.commutes (hu.aevalEquiv (X i))
    rw [hu.algebraMap_aevalEquiv,aeval_X] at h
    change g (u i) = x i
    rw [h]
    change aeval x (hu.aevalEquiv.symm (hu.aevalEquiv (X i))) = x i
    rw [AlgEquiv.symm_apply_apply,aeval_X]

end Change
end Gross
