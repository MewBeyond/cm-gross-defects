import Gross.PlaceSpans

/-! Sandwiching the fibre between the two exact systems. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))

abbrev LocalData (I E : Type) := (I → E) × (I → E)

def Realizes (x : I → E) (L : Submodule K (LocalData I E)) :=
  (∀ y u, (y,u) ∈ L → Allowed T R B x y u) ∧
  (∀ y, Allowed T R B x y 0 → (y,0) ∈ L)

def lift (x : I → E) :
    (LinearMap.ker (test T R R x)) →ₗ[K] LocalData I E :=
  ((weights x).prod 0).comp (LinearMap.ker (test T R R x)).subtype

lemma lift_injective {x : I → E} (hx : ∀ i, x i ≠ 0) :
    Injective (lift T R x) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  apply Subtype.ext
  funext i
  have e : c.val i • x i = 0 := congrFun (congrArg Prod.fst hc) i
  exact (smul_eq_zero.mp e).resolve_right (hx i)

variable [Fintype I]

theorem size (h2 : (2:K) ≠ 0) {x : I → E} {L : Submodule K (LocalData I E)}
    (hx : ∀ i, x i ≠ 0) (hs : Sharp T R B x) (h : Realizes T R B x L) :
    finrank K L = width T := by
  have he : L = LinearMap.range (lift T R x) := by
    apply le_antisymm
    · rintro ⟨y,u⟩ hy
      obtain ⟨c,b,hc,hb,hm,hp,hz⟩ := resolve T R B h2 (h.1 y u hy)
      rw [hs.2 b hp hz,map_zero] at hb
      exact ⟨⟨c,hm⟩,Prod.ext hc.symm hb.symm⟩
    · rintro _ ⟨c,rfl⟩
      exact h.2 _ (restore T R B x c.val c.2)
  rw [he,LinearMap.finrank_range_of_inj (lift_injective T R hx)]
  exact hs.1

def Optimal (x : I → E) :=
  (∀ i, x i ≠ 0) ∧ ∀ L : Submodule K (LocalData I E),
    Realizes T R B x L → finrank K L = width T

theorem cofinite (h2 : (2:K) ≠ 0) {p : I} {w : I → E}
    (hp : T = Set.univ ∨ p ∉ T) (hs : ∀ i ≠ p, w i = 0)
    (hn : ∀ i ∈ T, R w i ≠ 0) (hb : p ∈ T → B w p ≠ R w p)
    {x : I → E} (hx : ∀ i, x i ≠ 0) :
    {t : K | ¬ Optimal T R B (x+t • w)}.Finite := by
  have h (i : I) : {t : K | x i + t • w i = 0}.Finite :=
    avoid_zero (Or.inl (hx i))
  apply ((ranks T R B hp hs hn hb x).union (Set.finite_iUnion h)).subset
  intro a ha
  by_contra hh
  have hz (i : I) : (x+a • w) i ≠ 0 :=
    fun e => hh (Or.inr (Set.mem_iUnion.mpr ⟨i,e⟩))
  have hg : Sharp T R B (x+a • w) := by
    by_contra he
    exact hh (Or.inl he)
  exact ha ⟨hz,fun _ hL => size T R B h2 hz hg hL⟩

end Gross.Places
