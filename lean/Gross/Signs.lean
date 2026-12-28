import Gross.Profile
import Mathlib.Algebra.Algebra.Rat
import Mathlib.RingTheory.Localization.Module

/-!
Signed valuation tests. We write the multiplicative group additively,
so integer multiples mean taking integral powers.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {U I K : Type} [AddCommGroup U] [Field K] [CharZero K]

/-- For each requested entry we can use two valuations with a common
permutation pattern, differing by reversal of the designated row. -/
structure SignedOrbit (I U : Type) [AddCommGroup U] (p : U) where
  atom : I × I → U
  place : (U →+ ℤ) → Prop
  tests : ∀ i j : I, ∃ (σ : Equiv.Perm I) (v w : U →+ ℤ),
    σ j = i ∧ v p = w p ∧ place v ∧ place w ∧
    (∀ r s, v (atom (r,s)) ≠ 0 ↔ σ s = r) ∧
    ∀ r s, w (atom (r,s)) = if r = i then -v (atom (r,s)) else v (atom (r,s))

variable {p : U} (O : SignedOrbit I U p)

def SignedOrbit.neutral (u : U) := ∀ v, O.place v → v u = 0

theorem SignedOrbit.isolate (q : I × I) :
    ∃ t : U →+ ℤ, t p = 0 ∧ t (O.atom q) ≠ 0 ∧
    (∀ r, r ≠ q → t (O.atom r) = 0) ∧ ∀ u, O.neutral u → t u = 0 := by
  obtain ⟨i,j⟩ := q
  obtain ⟨σ,v,w,he,hp,hpv,hpw,hv,hw⟩ := O.tests i j
  refine ⟨v-w,sub_eq_zero.mpr hp,?_,?_,?_⟩
  · have h := (hv i j).mpr he
    rw [AddMonoidHom.sub_apply,hw,if_pos rfl]
    omega
  · rintro ⟨a,b⟩ hn
    rw [AddMonoidHom.sub_apply,hw]
    by_cases h : a = i
    · subst a
      have hh : σ b ≠ i := fun e => hn (Prod.ext rfl (σ.injective (e.trans he.symm)))
      have hz : v (O.atom (i,b)) = 0 := not_not.mp (fun e => hh ((hv _ _).mp e))
      simp [hz]
    simp [h]
  · exact fun u hu => sub_eq_zero.mpr ((hu v hpv).trans (hu w hpw).symm)

/-- The classical description of the kernel of the normalized logarithm,
restricted to the group in question. -/
def PowerKernel (p : U) (log : U →+ K) :=
  ∀ u, log u = 0 → ∃ a b : ℤ, a ≠ 0 ∧ a • u = b • p

omit [CharZero K] in
theorem PowerKernel.test {log : U →+ K} (h : PowerKernel p log)
    {u : U} (hu : log u = 0) (t : U →+ ℤ) (ht : t p = 0) : t u = 0 := by
  obtain ⟨a,b,ha,e⟩ := h u hu
  have he := congrArg t e
  simp only [map_zsmul, ht, smul_zero, zsmul_eq_mul] at he
  exact (mul_eq_zero.mp he).resolve_left ha

theorem SignedOrbit.linear [Fintype I] {log : U →+ K} (h : PowerKernel p log) :
    LinearIndependent ℚ (log ∘ O.atom) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let u := ∑ j, c j • O.atom j
  have hz : log u = 0 := by
    simpa only [u,map_sum,map_zsmul,Function.comp_apply] using hc
  obtain ⟨t,ht,hn,hj,_⟩ := O.isolate i
  have e := h.test hz t ht
  unfold u at e
  rw [map_sum,Finset.sum_eq_single i] at e
  · rw [map_zsmul,zsmul_eq_mul] at e
    exact (mul_eq_zero.mp e).resolve_right hn
  · intro j _ hne
    rw [map_zsmul,hj j hne,smul_zero]
  · simp

/-- The valuation argument works in the presence of auxiliary elements
of valuation zero at every prime above p. -/
theorem SignedOrbit.relative [Fintype I] {log : U →+ K} (h : PowerKernel p log)
    {J : Type} [Fintype J] (a : J → U) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (log ∘ a)) :
    LinearIndependent ℚ (log ∘ Sum.elim O.atom a) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let u := ∑ j, c j • Sum.elim O.atom a j
  have hz : log u = 0 := by
    simpa only [u,map_sum,map_zsmul,Function.comp_apply] using hc
  have hleft (i : I × I) : c (.inl i) = 0 := by
    obtain ⟨t,ht,hn,hj,hu⟩ := O.isolate i
    have e := h.test hz t ht
    unfold u at e
    rw [map_sum,Finset.sum_eq_single (.inl i)] at e
    · rw [map_zsmul,zsmul_eq_mul] at e
      exact (mul_eq_zero.mp e).resolve_right hn
    · rintro (j|j) _ hne
      · rw [map_zsmul,Sum.elim_inl,hj j (fun e => hne (congrArg Sum.inl e)),smul_zero]
      · rw [map_zsmul,Sum.elim_inr,hu _ (ha j),smul_zero]
    · simp
  have ht := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hi
  rw [Fintype.linearIndependent_iff] at ht
  rw [Fintype.sum_sum_type] at hc
  simp only [hleft,zero_smul,Finset.sum_const_zero,zero_add] at hc
  exact Sum.rec hleft (ht (fun j => c (.inr j)) hc)

end Gross
