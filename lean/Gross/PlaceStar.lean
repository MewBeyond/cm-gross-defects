import Gross.PlaceSize

/-! One supported vector tests both signs and every inactive split row. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))

variable {J : Type} (A : J → (I → E) →ₗ[K] K)
    (U : Submodule K (I → E))

structure Visible : Prop where
  row : ∀ i ∈ T, ∃ x ∈ U, R x i ≠ 0
  outside : ∀ j, ∃ x ∈ U, A j x ≠ 0

structure Pivot (p : I) : Prop extends Visible T R A U where
  active : ∃ w ∈ U, w ≠ 0
  only : ∀ w ∈ U, ∀ i ≠ p, w i = 0
  diagonal : p ∈ T → ∃ x ∈ U, B x p ≠ R x p

def tests (p : I) : Option (T ⊕ J) → (I → E) →ₗ[K] K
  | none => (LinearMap.proj p).comp (B-R)
  | some (.inl i) => (LinearMap.proj i.val).comp R
  | some (.inr j) => A j

variable [Fintype I] [Fintype J]

theorem simultaneous [Infinite K] {p : I} (h : Pivot T R B A U p) :
    ∃ w ∈ U, (∀ i ≠ p, w i = 0) ∧ (∀ i ∈ T, R w i ≠ 0) ∧
      (p ∈ T → B w p ≠ R w p) ∧ ∀ j, A j w ≠ 0 := by
  obtain ⟨w,hw,_,he⟩ := Gross.detect Finset.univ (tests T R B A p) U h.active
  refine ⟨w,hw,h.only w hw,?_,?_,?_⟩
  · intro i hi e
    obtain ⟨x,hx,hne⟩ := h.row i hi
    exact hne (he (some (.inl ⟨i,hi⟩)) (Finset.mem_univ _) e x hx)
  · intro hp e
    obtain ⟨x,hx,hne⟩ := h.diagonal hp
    exact hne (sub_eq_zero.mp (he none (Finset.mem_univ _) (sub_eq_zero.mpr e) x hx))
  · intro j e
    obtain ⟨x,hx,hne⟩ := h.outside j
    exact hne (he (some (.inr j)) (Finset.mem_univ _) e x hx)

def Good (x : I → E) := Optimal T R B x ∧ ∀ j, A j x ≠ 0

theorem generic [Infinite K] (h2 : (2:K) ≠ 0)
    {p : I} (hp : T = Set.univ ∨ p ∉ T) (h : Pivot T R B A U p) :
    ∃ w ∈ U, ∀ x : I → E, (∀ i, x i ≠ 0) →
      {a : K | ¬Good T R B A (x+a • w)}.Finite := by
  obtain ⟨w,hw,hs,hn,hb,he⟩ := simultaneous T R B A U h
  refine ⟨w,hw,?_⟩
  intro x hx
  have bad (j : J) : {a : K | A j (x+a • w) = 0}.Finite := by
    apply (avoid_zero (K := K) (x := A j x) (y := A j w) (Or.inr (he j))).subset
    exact fun a ha => by simpa only [Set.mem_setOf_eq,map_add,map_smul] using ha
  apply ((cofinite T R B h2 hp hs hn hb hx).union (Set.finite_iUnion bad)).subset
  intro a ha
  by_contra he'
  exact ha ⟨by by_contra h';exact he' (Or.inl h'),
    fun j h' => he' (Or.inr (Set.mem_iUnion.mpr ⟨j,h'⟩))⟩

theorem no_split [Nonempty I] (h2 : (2:K) ≠ 0) {x : I → E} (hx : ∀ i, x i ≠ 0) :
    Optimal ∅ R B x := by
  refine ⟨hx,fun L hL => ?_⟩
  apply size ∅ R B h2 hx _ hL
  constructor
  · have he : LinearMap.ker (test ∅ R R x) = ⊤ := by
      apply top_unique
      intro c _
      rw [LinearMap.mem_ker,zeros]
      simp
    rw [he,finrank_top,finrank_pi,width]
    have hpos : 0 < Fintype.card I := Fintype.card_pos
    simp
    exact hpos
  · intro b _ e
    exact funext fun i => congrFun e ⟨i,by simp⟩

end Gross.Places
