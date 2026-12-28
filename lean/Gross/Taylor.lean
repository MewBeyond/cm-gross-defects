import Gross.Velocity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-! A strict differential and its evaluation over dual numbers. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open TrivSqZeroExt

variable {K I S : Type} [NontriviallyNormedField K] [Fintype I]
  {f g : (I → K) → K} {F G : (I → Jet K) → Jet K}

def pack (a v : I → K) : I → Jet K := fun i => (a i,v i)

/-- A scalar polynomial evaluated in the base field and in dual numbers. -/
def Taylor (f : (I → K) → K) (F : (I → Jet K) → Jet K) : Prop :=
  (∀ (D : K →+* Jet K) (x : I → K), F (D ∘ x) = D (f x)) ∧
  ∀ x, ∃ L : (I → K) →L[K] K, HasStrictFDerivAt f L x ∧
    ∀ v, F (pack x v) = (f x,L v)

lemma Taylor.coord (i : I) :
    Taylor (K := K) (fun x => x i) (fun x => x i) :=
  ⟨fun _ _ => rfl,fun x => ⟨_,hasStrictFDerivAt_apply i x,fun _ => rfl⟩⟩

lemma Taylor.one : Taylor (I := I) (K := K) (fun _ => 1) (fun _ => 1) :=
  ⟨fun D _ => (map_one D).symm,fun x => ⟨_,hasStrictFDerivAt_const 1 x,fun _ => rfl⟩⟩

lemma Taylor.zero : Taylor (I := I) (K := K) (fun _ => 0) (fun _ => 0) :=
  ⟨fun D _ => (map_zero D).symm,fun x => ⟨_,hasStrictFDerivAt_const 0 x,fun _ => rfl⟩⟩

lemma Taylor.add (h : Taylor f F) (e : Taylor g G) :
    Taylor (fun x => f x + g x) (fun x => F x + G x) := by
  refine ⟨fun D x => by dsimp only; rw [h.1,e.1,map_add],fun x => ?_⟩
  obtain ⟨L,hL,l⟩ := h.2 x
  obtain ⟨J,hJ,j⟩ := e.2 x
  refine ⟨_,hL.add hJ,fun v => ?_⟩
  dsimp only
  rw [l,j]
  rfl

lemma Taylor.neg (h : Taylor f F) :
    Taylor (fun x => -f x) (fun x => -F x) := by
  refine ⟨fun D x => by dsimp only; rw [h.1,map_neg],fun x => ?_⟩
  obtain ⟨L,hL,l⟩ := h.2 x
  refine ⟨_,hL.neg,fun v => ?_⟩
  dsimp only
  rw [l]
  rfl

lemma Taylor.mul (h : Taylor f F) (e : Taylor g G) :
    Taylor (fun x => f x * g x) (fun x => F x * G x) := by
  refine ⟨fun D x => by dsimp only; rw [h.1,e.1,map_mul],fun x => ?_⟩
  obtain ⟨L,hL,l⟩ := h.2 x
  obtain ⟨J,hJ,j⟩ := e.2 x
  refine ⟨_,hL.mul hJ,fun v => ?_⟩
  dsimp only
  rw [l,j]
  apply TrivSqZeroExt.ext
  · rfl
  change f x * J v + L v * g x = f x * J v + g x * L v
  rw [mul_comm (L v)]

lemma Taylor.sum [Fintype S] {a : S → (I → K) → K} {b : S → (I → Jet K) → Jet K}
    (h : ∀ i, Taylor (a i) (b i)) :
    Taylor (fun x => ∑ i, a i x) (fun x => ∑ i, b i x) := by
  refine ⟨fun D x => by rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (h i).1 D x,
    fun x => ?_⟩
  choose L hL h' using fun i => (h i).2 x
  refine ⟨_,HasStrictFDerivAt.fun_sum (u := Finset.univ) (fun i _ => hL i),fun v => ?_⟩
  simp_rw [h']
  apply TrivSqZeroExt.ext
  · rw [fst_sum]
    rfl
  · rw [snd_sum,ContinuousLinearMap.sum_apply]
    rfl

lemma Taylor.vector [Fintype S] {a : (I → K) → S → K} {b : (I → Jet K) → S → Jet K}
    (h : ∀ i, Taylor (fun x => a x i) (fun x => b x i)) (x : I → K) :
    ∃ L : (I → K) →L[K] (S → K), HasStrictFDerivAt a L x ∧
      ∀ v, b (pack x v) = pack (a x) (L v) := by
  choose L hL h' using fun i => (h i).2 x
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL,fun v => funext fun i => h' i v⟩

omit [Fintype I] in
lemma Taylor.onto [Fintype S] [CharZero K] {E : Type} [Field E] [Algebra E K]
    {a : (I → K) → S → K} {b : (I → Jet K) → S → Jet K}
    (h : ∀ i, Taylor (fun x => a x i) (fun x => b x i)) {x : I → K}
    (hi : AlgebraicIndependent E (a x)) {L : (I → K) →L[K] (S → K)}
    (hd : ∀ v, b (pack x v) = pack (a x) (L v)) : Function.Surjective L := by
  intro w
  obtain ⟨D,hD,hw⟩ := velocity hi w
  let v := fun i => (D (x i)).snd
  have he : pack x v = D ∘ x :=
    funext fun i => TrivSqZeroExt.ext (hD _).symm rfl
  refine ⟨v,funext fun i => ?_⟩
  have hh := congrFun (hd v) i
  rw [he] at hh
  have hh' : b (D ∘ x) i = D (a x i) := (h i).1 D x
  rw [hh'] at hh
  exact (congrArg TrivSqZeroExt.snd hh.symm).trans (hw i)

end Gross.Spectrum
