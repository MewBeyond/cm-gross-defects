import Gross.Profile
import Gross.CrossBlock
import Gross.Wedge

/-! The horizontal rectangle for the exterior equations. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  (R : Matrix I I K) (x : I → K)

abbrev Live := Active x ⊕ Silent R.mulVecLin x

/-- The transposed rectangle uses the silent places for R, even
though its entries are drawn from the transpose. -/
def other : Matrix (Live R x) (Active x) K :=
  R.transpose.submatrix (liveRow R x) Subtype.val

theorem generic_pair (h : Generic F R) :
    AlgebraicIndependent F (CrossBlock.entries (block R x) (other R x)) := by
  let f : (Live R x × Active x) ⊕ (Silent R.mulVecLin x × Active x) → I × I :=
    Sum.elim (fun a => (liveRow R x a.1,a.2.val)) (fun a => (a.2.val,a.1.val))
  have he : CrossBlock.entries (block R x) (other R x) =
      (fun ij : I × I => R ij.1 ij.2) ∘ f := by
    funext a
    cases a <;> rfl
  rw [he]
  apply AlgebraicIndependent.comp h f
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨r,s⟩|⟨r,s⟩) e
  · exact congrArg Sum.inl (Prod.ext (live_inj R x (congrArg Prod.fst e))
      (Subtype.ext (congrArg Prod.snd e)))
  · exact (j.2 ((congrArg x (show j.val = r.val from congrArg Prod.snd e)).trans r.2.1)).elim
  · exact (s.2 ((congrArg x (show s.val = i.val from congrArg Prod.snd e.symm)).trans i.2.1)).elim
  · exact congrArg Sum.inr (Prod.ext (Subtype.ext (congrArg Prod.snd e))
      (Subtype.ext (congrArg Prod.fst e)))

def noExtra (y : I → K) := ∀ i, i ∉ Set.range (liveRow R x) → y i = 0

lemma outside {y : I → K} (h : y ∈ relaxed (localPair R.mulVecLin) x) :
    noExtra R x y := by
  intro i hi
  have hx : x i = 0 := by
    by_contra e
    exact hi ⟨.inl ⟨i,e⟩,rfl⟩
  have hr : R.mulVecLin x i ≠ 0 := fun e => hi ⟨.inr ⟨i,hx,e⟩,rfl⟩
  have he : x i * R.mulVecLin y i = R.mulVecLin x i * y i := mem_relaxed.mp h i
  rw [hx,zero_mul] at he
  exact (mul_eq_zero.mp he.symm).resolve_left hr

lemma row_live {y : I → K} (hy : noExtra R x y) (i : Active x) :
    (shift (other R x) (ratio R x)).transpose.mulVecLin (y ∘ liveRow R x) i =
      R.mulVecLin y i - ratio R x i * y i := by
  have he : (∑ j : Live R x, R i (liveRow R x j) * y (liveRow R x j)) =
      R.mulVecLin y i :=
    Fintype.sum_of_injective (liveRow R x) (live_inj R x) _ (fun j => R i j * y j)
      (fun j hj => by dsimp only; rw [hy j hj,mul_zero]) (fun _ => rfl)
  change (∑ j : Live R x, shift (other R x) (ratio R x) j i * y (liveRow R x j)) = _
  simp only [shift,Matrix.of_apply,other,Matrix.submatrix_apply,Matrix.transpose_apply,
    sub_mul,Finset.sum_sub_distrib,he]
  simp [ite_mul,liveRow]

def weakSolution := LinearMap.ker (shift (other R x) (ratio R x)).transpose.mulVecLin

lemma weak_iff {y : I → K} (hy : noExtra R x y) :
    y ∈ relaxed (localPair R.mulVecLin) x ↔ y ∘ liveRow R x ∈ weakSolution R x := by
  rw [mem_relaxed,weakSolution,LinearMap.mem_ker,funext_iff]
  constructor
  · intro h i
    rw [row_live R x hy,Pi.zero_apply,sub_eq_zero,ratio,div_mul_eq_mul_div,
      eq_div_iff i.2,mul_comm]
    exact h i
  · intro h i
    change x i * R.mulVecLin y i = R.mulVecLin x i * y i
    by_cases hi : x i = 0
    · rw [hi,zero_mul]
      by_cases hr : R.mulVecLin x i = 0
      · rw [hr,zero_mul]
      have ho : i ∉ Set.range (liveRow R x) := by
        rintro ⟨j|j,rfl⟩
        · exact j.2 hi
        · exact hr j.2.2
      rw [hy i ho,mul_zero]
    · have e := h ⟨i,hi⟩
      rw [row_live R x hy,Pi.zero_apply,sub_eq_zero,ratio] at e
      change R.mulVecLin y i = R.mulVecLin x i / x i * y i at e
      rw [e,← mul_assoc,mul_div_cancel₀ _ hi]

def weakEquiv : relaxed (localPair R.mulVecLin) x ≃ₗ[K] weakSolution R x where
  toFun y := ⟨y.val ∘ liveRow R x,(weak_iff R x (outside R x y.2)).mp y.2⟩
  invFun w :=
    let y := Function.extend (liveRow R x) w.val 0
    have ho : noExtra R x y := fun i hi => Function.extend_apply' _ _ _ hi
    have he : y ∘ liveRow R x = w.val := funext ((live_inj R x).extend_apply w.val 0)
    ⟨y,(weak_iff R x ho).mpr (he.symm ▸ w.2)⟩
  left_inv y := Subtype.ext (by
    funext i
    change Function.extend (liveRow R x) (y.val ∘ liveRow R x) 0 i = y.val i
    by_cases hi : i ∈ Set.range (liveRow R x)
    · obtain ⟨j,rfl⟩ := hi
      exact (live_inj R x).extend_apply _ _ j
    · rw [outside R x y.2 i hi]
      exact Function.extend_apply' _ _ _ hi)
  right_inv w := Subtype.ext (funext ((live_inj R x).extend_apply w.val 0))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem weak_size :
    finrank K (relaxed (localPair R.mulVecLin) x) =
    finrank K (solution (other R x) (ratio R x)) + Fintype.card (Silent R.mulVecLin x) := by
  rw [(weakEquiv R x).finrank_eq,weakSolution]
  have h := shift_size (other R x) (ratio R x)
  have e := (shift (other R x) (ratio R x)).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,Matrix.rank_transpose,finrank_pi,Fintype.card_sum] at e
  omega

end Gross
