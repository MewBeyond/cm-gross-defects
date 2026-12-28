import Gross.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Independence of the slopes and the normalized basis matrices of
a complementary family of maximal thin subspaces. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]

theorem Costs.independent {x : I → K} (h : Costs F x (Fintype.card I)) :
    AlgebraicIndependent F x := by
  apply algebraicIndependent_of_finite_type' (algebraMap F K).injective
  intro t _ _ i hi ha
  let J := {j : I // j ≠ i}
  let y : J → K := fun j => x j
  have hs : x '' t ⊆ Set.range y := by
    rintro _ ⟨j,hj,rfl⟩
    exact ⟨⟨j,fun e => hi (e ▸ hj)⟩,rfl⟩
  have hu : x i ∈ known F (x '' t) := ha
  have he := h J y (by
    intro j
    by_cases e : j = i
    · rw [e]
      exact known_mono hs hu
    exact known_mem F ⟨⟨j,e⟩,rfl⟩)
  have lt := Fintype.card_lt_of_injective_not_surjective (fun j : J => j.val)
    Subtype.val_injective (by
      intro hh
      obtain ⟨j,hj⟩ := hh i
      exact j.2 hj)
  exact lt.not_ge he

namespace Simultaneous

lemma descent [DecidableEq I] (W : Subfield K) (R P : Matrix I I K)
    (hp : IsUnit P) (h : ∀ i j, P i j ∈ W)
    (hr : ∀ i j, (R * P) i j ∈ W) : ∀ i j, R i j ∈ W := by
  let P' : Matrix I I W := Matrix.of fun i j => ⟨P i j,h i j⟩
  let Y : Matrix I I W := Matrix.of fun i j => ⟨(R * P) i j,hr i j⟩
  let f : W →+* K := W.subtype
  have he : f.mapMatrix P' = P := rfl
  have hy : f.mapMatrix Y = R * P := rfl
  have hu : IsUnit P'.det := by
    apply isUnit_iff_ne_zero.mpr
    intro bad
    have hv := (Matrix.isUnit_iff_isUnit_det P).mp hp
    rw [← he,← RingHom.map_det,bad,map_zero] at hv
    exact hv.ne_zero rfl
  have hm : Y * P'⁻¹ * P' = Y := Matrix.nonsing_inv_mul_cancel_right P' Y hu
  have hk : f.mapMatrix (Y * P'⁻¹) = R := hp.mul_left_inj.mp (by
    rw [← he,← map_mul,hm,hy,he])
  intro i j
  rw [← hk]
  exact ((Y * P'⁻¹) i j).2

variable {S T : Type} (rows : S → (S × S) ≃ (S ⊕ T))
  (G : S × T × S → K) (l : (S × S) × S → K)

/-- Columns are indexed by a subspace and a basis index. Each block
is written in its own Grassmannian chart. -/
def bases : Matrix (S × S) (S × S) K := Matrix.of fun i j =>
  Sum.elim (fun a => if a = j.2 then 1 else 0)
    (fun r => G (j.1,r,j.2)) (rows j.1 i)

variable [Fintype S] [Fintype T] [DecidableEq S] [Nonempty S]

theorem independent {R : Matrix (S × S) (S × S) K} (hR : Generic F R)
    (hp : IsUnit (bases rows G))
    (hm : ∀ i j, (R * bases rows G) i j = l (i,j.1) * bases rows G i j) :
    AlgebraicIndependent F (Sum.elim l G) := by
  have hc : Fintype.card S * Fintype.card S = Fintype.card S + Fintype.card T := by
    simpa only [Fintype.card_prod,Fintype.card_sum] using
      Fintype.card_congr (rows (Classical.choice ‹Nonempty S›))
  apply Costs.independent
  intro H _ a ha
  let W := known F (Set.range a)
  have h (i j) : bases rows G i j ∈ W := by
    simp only [bases,Matrix.of_apply]
    cases rows j.1 i with
    | inl b =>
      simp only [Sum.elim_inl]
      split
      · exact W.one_mem
      · exact W.zero_mem
    | inr b => exact ha (.inr (j.1,b,j.2))
  have hr := descent W R (bases rows G) hp h (fun i j => by
    rw [hm]
    exact W.mul_mem (ha (.inl (i,j.1))) (h i j))
  have hsize := independent_cost hR H a (fun i => hr i.1 i.2)
  simp only [Fintype.card_prod,Fintype.card_sum] at hsize ⊢
  refine le_trans (le_of_eq ?_) hsize
  calc
    _ = Fintype.card S * Fintype.card S * (Fintype.card S + Fintype.card T) := by ring
    _ = _ := by rw [← hc]

end Simultaneous
end Gross
