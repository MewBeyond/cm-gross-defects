import Gross.RigidChart

/-! The differential of the data map is onto. Two coordinate projections are injective on the indicated tangent spaces. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open TrivSqZeroExt Finset Matrix
variable {S Z J H K R : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H]

namespace Index

variable (d : Index S J H)

omit [Fintype Z] in
lemma slope_eq [CommRing R] (x : d.Data Z → R) (i : S) :
    (∑ j, d.output x (.inl (.inl i,j)) * d.vector x j) =
      d.slope x i * d.vector x i := by
  simp only [output,Sum.elim_inl,add_mul,sum_add_distrib,d.relation,zero_add,Sum.inl.injEq]
  simp [ite_mul]

section
variable [Field K] {x : d.Data Z → K} {y : d.Data Z → Jet K}

omit [Fintype Z] in
lemma constant_slopes (hn : ∀ i, d.vector x i ≠ 0)
    (he : ∀ i, d.output y i = inl (d.output x i))
    (hv : ∀ i, d.vector y i = inl (d.vector x i)) :
    ∀ i, d.slope y i = inl (d.slope x i) := by
  intro i
  have hm := d.slope_eq y i
  simp_rw [he,hv,← TrivSqZeroExt.inl_mul,← TrivSqZeroExt.inl_sum,d.slope_eq] at hm
  rw [TrivSqZeroExt.inl_mul] at hm
  have hu : IsUnit (inl (d.vector x i) : Jet K) :=
    TrivSqZeroExt.isUnit_inl_iff.mpr (isUnit_iff_ne_zero.mpr (hn i))
  exact hu.mul_left_inj.mp hm.symm

end

end Index

/-- A, B, C are the slopes, the normalized vector and the fixed entries.
Only the number of free marking variables enters the rank test. -/
structure Tangent {X Y S K : Type} [Fintype X] [Fintype Y] [Fintype S]
    [NontriviallyNormedField K] (p : S) (f : (X → K) → Y → K)
    (a b : (X → K) → S → K) (x : X → K) (T : Type) where
  data : (X → K) →L[K] (Y → K)
  slope : (X → K) →L[K] (S → K)
  vec : (X → K) →L[K] (S → K)
  label : (X → K) →ₗ[K] (T → K)
  d_data : HasStrictFDerivAt f data x
  d_slope : HasStrictFDerivAt a slope x
  d_vec : HasStrictFDerivAt b vec x
  onto : Function.Surjective data
  unique : ∀ v, data v = 0 → slope v = 0 → label v = 0 → v = 0
  detect : ∀ v, data v = 0 → vec v = 0 → v = 0
  anchor : ∀ v, vec v p = 0

namespace Index

variable (d : Index S J H)
  {F : Type} [NontriviallyNormedField K] [CharZero K] [Field F] [Algebra F K]

theorem tangent {x : d.Data Z → K}
    (hc : Pivots (d.vert x) d.f) (hr : Pivots (d.horiz x) d.g)
    (hn : ∀ i, d.vector x i ≠ 0) (hi : AlgebraicIndependent F (d.output x)) :
    Nonempty (Tangent d.p d.output d.slope d.vector x d.Marks) := by
  obtain ⟨A,hA,a⟩ := Taylor.vector d.t_slope x
  obtain ⟨B,hB,b⟩ := Taylor.vector d.t_vector x
  obtain ⟨C,hC,c⟩ := Taylor.vector d.t_output x
  let m : (d.Data Z → K) →ₗ[K] (d.Marks → K) :=
    LinearMap.pi fun i => LinearMap.proj (.inr (.inr (.inr i)))
  have constC (v) (h : C v = 0) : ∀ i, d.output (pack x v) i = inl (d.output x i) := by
    intro i
    rw [c,h]
    rfl
  refine ⟨⟨C,A,B,m,hC,hA,hB,Taylor.onto d.t_output hi c,?_,?_,?_⟩⟩
  · intro v hv h h'
    have he (i) : d.slope (pack x v) i = inl (d.slope x i) := by rw [a,h]; rfl
    exact funext (d.frozen hc hr (constC v hv) he (fun j => congrFun h' j))
  · intro v hv h
    have he (i) : d.vector (pack x v) i = inl (d.vector x i) := by rw [b,h]; rfl
    exact funext (d.frozen hc hr (constC v hv) (d.constant_slopes hn (constC v hv) he)
      (d.mark_zero he))
  · intro v
    have h := congrFun (b v) d.p
    rw [vector_one] at h
    exact congrArg TrivSqZeroExt.snd h.symm

end Index

end Gross.Spectrum
