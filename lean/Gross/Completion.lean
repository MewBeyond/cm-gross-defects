import Gross.Profile
import Gross.Families

/-! Translating between diagonal completion and defect. The existence
of a completion over an algebraically closed field is a separate input. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {I K F : Type} [Field K] [Field F] [Algebra F K] [Fintype I]

def diagonalSpace (A : (I → K) →ₗ[K] (I → K)) (c : I → K) :=
  LinearMap.ker (A - LinearMap.pi (fun i => c i • LinearMap.proj i))

omit [Fintype I] in
theorem diagonal_thin (A : (I → K) →ₗ[K] (I → K)) (c : I → K) :
    Thin (localPair A) (diagonalSpace A c) := by
  intro i
  refine ⟨(1,c i),fun x hx => ⟨x i,?_⟩⟩
  have he : A x i - c i * x i = 0 := congrFun (LinearMap.mem_ker.mp hx) i
  rw [localPair_apply]
  exact Prod.ext (mul_one _).symm ((sub_eq_zero.mp he).trans (mul_comm _ _))

/-- A quantitative version of the passage from a completion to a point. -/
theorem from_completion [Infinite K] (A : (I → K) →ₗ[K] (I → K)) (c : I → K)
    (k : ℕ) (hk : 0 < k) (hc : k ≤ finrank K (diagonalSpace A c)) :
    ∃ x ≠ 0, k ≤ finrank K (fiber (localPair A) x) := by
  obtain ⟨x,_,hx,ht⟩ := (diagonal_thin A c).realize (hk.trans_le hc)
  exact ⟨x,hx,hc.trans (finrank_mono ht)⟩

def Attains (R : Matrix I I K) (k : ℕ) : Prop :=
  (∃ x ≠ 0, defect (signed R.mulVecLin) (0,x) + 1 = k) ∧
    ∀ a x, ((a,x) : K × (I → K)) ≠ 0 → defect (signed R.mulVecLin) (a,x) + 1 ≤ k

variable [CharZero K] {R : Matrix I I K}

/-- The upper bound is attained over any field in which this completion
exists. No descent of a geometric point is built into this statement. -/
theorem sharp (h : Generic F R) (k : ℕ) (hk : 0 < k) (hu : Fintype.card I < (k+1)^2)
    (hc : ∃ c, k ≤ finrank K (diagonalSpace R.mulVecLin c)) : Attains R k := by
  have hall (a : K) (x : I → K) (hne : (a,x) ≠ 0) :
      defect (signed R.mulVecLin) (a,x) + 1 ≤ k := by
    by_cases ha : a = 0
    · subst a
      have hx : x ≠ 0 := fun e => hne (by rw [e]; rfl)
      have hs := (square_bound h x hx).trans_lt hu
      by_contra! hh
      exact hs.not_ge (Nat.pow_le_pow_left hh 2)
    rw [mixed h.injective ha]
    exact hk
  obtain ⟨c,he⟩ := hc
  obtain ⟨x,hx,ht⟩ := from_completion R.mulVecLin c k hk he
  have hm := hall 0 x (fun e => hx (congrArg Prod.snd e))
  refine ⟨⟨x,hx,le_antisymm hm ?_⟩,hall⟩
  rwa [anti h.injective hx,← size_fiber _ hx]

end Gross
