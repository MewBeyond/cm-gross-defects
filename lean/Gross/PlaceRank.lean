import Gross.PlaceSystem

/-! Exact dimension and exclusion of plus solutions outside a finite set. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))

variable [Fintype I]

def width := max 1 (Fintype.card I - Fintype.card T)

lemma free_count (p : I) (hp : T = Set.univ ∨ p ∉ T) :
    Fintype.card (free T p) = width T := by
  rcases hp with rfl|hp
  · have he : free (Set.univ : Set I) p = {p} := by
      ext i
      simp [free]
    rw [width,Fintype.card_setUniv,he]
    simp
  have he : free T p = Tᶜ := by
    ext i
    change (i ∉ T ∨ i = p) ↔ i ∉ T
    exact ⟨fun h => h.elim id (fun e => e.symm ▸ hp),Or.inl⟩
  rw [he]
  have c : Fintype.card (Tᶜ : Set I) = Fintype.card I - Fintype.card T :=
    Fintype.card_subtype_compl (fun i => i ∈ T)
  have h : 0 < Fintype.card (Tᶜ : Set I) := Fintype.card_pos_iff.mpr ⟨⟨p,hp⟩⟩
  rw [width,← c,max_eq_right h]
  have uniq (a b : Fintype ↥(Tᶜ : Set I)) : @Fintype.card _ a = @Fintype.card _ b :=
    congrArg (@Fintype.card _) (Subsingleton.elim a b)
  apply uniq

lemma lower (p : I) (x : I → E) :
    width T ≤ finrank K (LinearMap.ker (test T R R x)) := by
  let f := test T R R x
  apply max_le
  · change 0 < finrank K (LinearMap.ker f)
    rw [Module.finrank_pos_iff_exists_ne_zero]
    refine ⟨⟨_,const_member T R x⟩,?_⟩
    exact fun he => one_ne_zero (congrFun (congrArg Subtype.val he) p)
  · have e := f.finrank_range_add_finrank_ker
    have h := Submodule.finrank_le (LinearMap.range f)
    rw [finrank_pi] at e h
    change _ ≤ finrank K (LinearMap.ker f)
    omega

lemma bound {f : (I → K) →ₗ[K] (T → K)} {S : Set I}
    (h : ¬ ∃ c, f c = 0 ∧ cutTo S c = 0 ∧ c ≠ 0) :
    finrank K (LinearMap.ker f) ≤ Fintype.card S := by
  let g : (LinearMap.ker f) →ₗ[K] (S → K) := (cutTo S).comp (LinearMap.ker f).subtype
  have hg : Injective g := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    apply Subtype.ext
    by_contra hn
    exact h ⟨x.val,x.2,hx,hn⟩
  simpa only [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hg

def Sharp (x : I → E) : Prop :=
  finrank K (LinearMap.ker (test T R R x)) = width T ∧
  ∀ b : I → K, test T R B x b = 0 → cutTo (Tᶜ) b = 0 → b = 0

theorem ranks {p : I} {w : I → E} (hp : T = Set.univ ∨ p ∉ T)
    (hs : ∀ i ≠ p, w i = 0) (hn : ∀ i ∈ T, R w i ≠ 0)
    (hb : p ∈ T → B w p ≠ R w p) (x : I → E) :
    {t : K | ¬ Sharp T R B (x+t • w)}.Finite := by
  have hm := tested (test T R R x) _ _ (star_minus T R hs hn)
  have he := tested (test T R B x) _ _ (star_plus T R B hs hn hb)
  apply (hm.union he).subset
  intro t ht
  by_contra hh
  apply ht
  constructor
  · apply le_antisymm _ (lower T R p _)
    rw [← free_count T p hp,pencil_test]
    exact bound T (fun h => hh (Or.inl h))
  · intro b h h0
    by_contra hne
    rw [pencil_test] at h
    exact hh (Or.inr ⟨b,h,h0,hne⟩)

end Gross.Places
