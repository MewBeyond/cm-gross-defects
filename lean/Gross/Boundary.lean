import Gross.Characters
import Gross.Closure

/-! Large discrepancies between the closed rank test and the true defect.
We work before quotienting by the given character. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


open Finset

variable {K I J V : Type*} [Field K] [AddCommGroup V] [Module K V]

theorem many_silent [Fintype I] (L : I → (I → K) →ₗ[K] K × K) (r : ℕ)
    (hr : 2*r < Fintype.card I) :
    ∃ x ≠ 0, r ≤ finrank K (relaxed L x) := by
  obtain ⟨Q,hQ,hq⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset I)) (n := r) (by rw [card_univ]; omega)
  obtain ⟨x,hx,hout,hkill⟩ := reserve L (U := ⊥) (S := ⊤) Q
    (by rw [hq]; simpa using hr)
  obtain ⟨T,hsup,_,hsize,hcut,_⟩ := extendOnce L
    (U := ⊥) (S := ⊤) bot_le (univ \ Q) (by simp) hx hout
  have ht : T ≤ relaxed L x := by
    intro y hy
    apply mem_relaxed.mpr
    intro i
    by_cases hi : L i x = 0
    · simp [hi]
    have hne : i ∉ Q := fun he => hi (hkill _ he)
    obtain ⟨w,hw⟩ := hcut i (mem_sdiff.mpr ⟨mem_univ _,hne⟩)
    exact cross (((hw x (hsup (Submodule.mem_sup_right (mem_span_singleton_self x)))).swap hi).trans
      (hw y hy))
  rw [card_sdiff_of_subset hQ,card_univ,hq,finrank_top,finrank_pi] at hsize
  exact ⟨x,hout,le_trans (by omega) (finrank_mono ht)⟩

theorem bottom_gap [Fintype I] [Infinite K] [FiniteDimensional K V]
    {L : I → V →ₗ[K] K × K} (hs : Separates L) {x : V} (hx : x ≠ 0) :
    ∃ y ≠ 0, defect L y = 0 ∧ finrank K (relaxed L x) ≤ finrank K (relaxed L y) := by
  obtain ⟨y,hy,hyx,he⟩ := descend hs hx 1 (defect L x) le_rfl
    (by rw [size_fiber L hx,add_comm])
  exact ⟨y,hy,by rw [defect,he],finrank_mono (relaxed_mono hyx)⟩

variable [CharZero K] [Fintype I] [Nonempty I] [FiniteDimensional K V]
  {L : I × Bool → V →ₗ[K] K × K} {U : (I → K) →ₗ[K] (J → K)}
  {B A : (I → K) →ₗ[K] (I → K)}

theorem Reciprocity.gap (D : Reciprocity L U B A) (r : ℕ) (hr : 2*r < Fintype.card I) :
    ∃ y ≠ 0, defect L y = 0 ∧ r ≤ finrank K (relaxed L y) := by
  obtain ⟨x,hx,hg⟩ := many_silent (localPair A) r hr
  let f := D.realizeMap.comp (antiIn I K)
  have hi : Function.Injective f :=
    D.injective.comp fun _ _ e => congrArg Prod.snd e
  have hx' : f x ≠ 0 := fun e => hx (hi (e.trans (map_zero f).symm))
  obtain ⟨y,hy,hd,hf⟩ := bottom_gap D.separates hx'
  refine ⟨y,hy,hd,hg.trans (le_trans ?_ hf)⟩
  let S := relaxed (localPair A) x
  let g := f.comp S.subtype
  have ht : Function.Injective g := hi.comp Subtype.val_injective
  have hle : LinearMap.range g ≤ relaxed L (f x) := by
    rintro _ ⟨v,rfl⟩
    apply mem_relaxed.mpr
    rintro ⟨i,b⟩
    have he : x i * A v.val i = A x i * v.val i := mem_relaxed.mp v.2 i
    change (L (i,b) (D.realizeMap (0,x))).1 * (L (i,b) (D.realizeMap (0,v.val))).2 =
      (L (i,b) (D.realizeMap (0,x))).2 * (L (i,b) (D.realizeMap (0,v.val))).1
    cases b <;> simp [D.realize_eq,he]
  exact (LinearMap.finrank_range_of_inj ht).symm.le.trans (finrank_mono hle)

end Gross
