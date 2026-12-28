import Gross.Stair
import Gross.Levels

/-! All two-coordinate projections encode a restriction map of
arbitrary finite target dimension, including its zero fibre. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K V I J : Type*} [Field K] [AddCommGroup V] [Module K V]
  (L : I → V →ₗ[K] (J → K))

def twoRows (q : I × J × J) : V →ₗ[K] K × K :=
  ((LinearMap.proj q.2.1).prod (LinearMap.proj q.2.2)).comp (L q.1)

theorem twoRows_fiber (x : V) : fiber (twoRows L) x = fiber L x := by
  ext y
  constructor
  · intro h i
    by_cases hi : L i x = 0
    · refine ⟨0,?_⟩
      funext j
      obtain ⟨a,ha⟩ := h (i,j,j)
      have he : L i y j = a * L i x j := congrArg Prod.fst ha
      simp [he,hi]
    obtain ⟨j,hj⟩ : ∃ j, L i x j ≠ 0 := by
      by_contra! hn
      exact hi (funext hn)
    refine ⟨L i y j / L i x j,?_⟩
    funext k
    obtain ⟨a,ha⟩ := h (i,j,k)
    have he : L i y j = a * L i x j := congrArg Prod.fst ha
    rw [he,mul_div_cancel_right₀ _ hj]
    exact congrArg Prod.snd ha
  · rintro h ⟨i,j,k⟩
    obtain ⟨a,ha⟩ := h i
    exact ⟨a,Prod.ext (congrFun ha j) (congrFun ha k)⟩

theorem twoRows_sep (h : Separates L) : Separates (twoRows L) := by
  intro x hx
  exact h _ fun i => funext fun j => congrArg Prod.fst (hx (i,j,j))

theorem twoRows_thin [Infinite K] [Fintype I] [Fintype J]
    [FiniteDimensional K V] (U : Submodule K V) (hu : 0 < finrank K U) :
    Thin (twoRows L) U ↔ Thin L U := by
  constructor
  · intro ht
    obtain ⟨x,_,_,hx⟩ := ht.realize hu
    rw [twoRows_fiber] at hx
    exact fun i => ⟨L i x,fun _ hy => hx hy i⟩
  · rintro ht ⟨i,j,k⟩
    obtain ⟨w,hw⟩ := ht i
    refine ⟨(w j,w k),fun v hv => ?_⟩
    obtain ⟨a,ha⟩ := hw v hv
    exact ⟨a,Prod.ext (congrFun ha j) (congrFun ha k)⟩

section Coordinates

variable {F X T D : Type} [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
    [NormedAddCommGroup X] [NormedSpace F X] [FiniteDimensional F X] [Fintype T] [Fintype D]

theorem all_targets (N : T → X →ₗ[F] (D → F)) (hs : Separates N) (x : X)
    (r : ℕ) :
    x ∈ closure {v | v ≠ 0 ∧ r ≤ defect N v} ↔
    ∃ U : Submodule F X, x ∈ U ∧ Thin N U ∧ r+1 ≤ finrank F U := by
  have he : defect (twoRows N) = defect N := by
    funext v
    rw [defect,twoRows_fiber,defect]
  rw [← he,levels _ (twoRows_sep N hs) _]
  exact ⟨fun ⟨U,hu,ht,hd⟩ => ⟨U,hu,(twoRows_thin N U (by omega)).mp ht,hd⟩,
    fun ⟨U,hu,ht,hd⟩ => ⟨U,hu,(twoRows_thin N U (by omega)).mpr ht,hd⟩⟩

end Coordinates

end Gross
