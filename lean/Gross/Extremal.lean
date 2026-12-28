import Gross.DualBounds
import Gross.Boundary

/-! Exact maximum of exterior nullity in dimension at least five. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

theorem extremal_count {d s z k w : ℕ} (hd : 5 ≤ d) (hs : s+z ≤ d)
    (hp : 1 ≤ k) (hk : k ≤ w) (hz : z ≤ w)
    (hc : k*(k+z) + (w-z)*(w-k) ≤ s) (ht : (w-z)*w ≤ s) :
    w ≤ (d-1)/2 := by
  by_cases hw : w ≤ 2
  · omega
  have he := Nat.le_mul_of_pos_left (k+z) hp
  by_cases h0 : w-z = 0
  · omega
  by_cases h1 : w-z = 1
  · rw [h1,one_mul] at hc
    omega
  by_cases h2 : z = 0
  · have hu := Nat.mul_le_mul_right w (show 3 ≤ w-z by omega)
    omega
  have hu := Nat.mul_le_mul_right w (show 2 ≤ w-z by omega)
  omega

variable {K F V I J : Type} [Field K] [CharZero K] [Field F] [Algebra F K]
  [Fintype I] {R : Matrix I I K}

theorem weak_bound (h : Generic F R) (hd : 5 ≤ Fintype.card I)
    (a : K) (x : I → K) (he : (a,x) ≠ 0) :
    finrank K (relaxed (signed R.mulVecLin) (a,x)) ≤ (Fintype.card I-1)/2 := by
  by_cases ha : a = 0
  · subst a
    have hx : x ≠ 0 := fun e => he (by rw [e]; rfl)
    obtain ⟨hk,hz,hc,ht,_⟩ := two_bounds h x hx
    have hs := Fintype.card_le_of_injective (liveRow R x) (live_inj R x)
    rw [Fintype.card_sum] at hs
    exact extremal_count hd hs (Nat.succ_pos _) hk hz hc ht
  rw [weak_mixed h.injective ha]
  omega

variable [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nonempty I]
  {L : I × Bool → V →ₗ[K] K × K} {U : (I → K) →ₗ[K] (J → K)}
  {B A : (I → K) →ₗ[K] (I → K)}

omit [Fintype I] [FiniteDimensional K V] in
theorem Reciprocity.weak_eq (D : Reciprocity L U B A) (hu : PlusRank U)
    (x : K × (I → K)) :
    finrank K (relaxed L (D.realizeMap x)) = finrank K (relaxed (signed A) x) := by
  let e := D.coordinates hu
  have iff' (y : K × (I → K)) :
      e y ∈ relaxed L (D.realizeMap x) ↔ y ∈ relaxed (signed A) x := by
    change D.realizeMap y ∈ _ ↔ _
    simp only [mem_relaxed,D.realize_eq]
  let w : relaxed (signed A) x ≃ₗ[K] relaxed L (D.realizeMap x) :=
    { toFun := fun y => ⟨e y.val,(iff' _).mpr y.2⟩
      invFun := fun y => ⟨e.symm y.val,(iff' _).mp (by rw [e.apply_symm_apply]; exact y.2)⟩
      left_inv := fun y => Subtype.ext (e.symm_apply_apply y.val)
      right_inv := fun y => Subtype.ext (e.apply_symm_apply y.val)
      map_add' := fun _ _ => Subtype.ext (map_add e _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul e _ _) }
  exact w.finrank_eq.symm

theorem exact_max (D : Reciprocity L U B R.mulVecLin) (hu : PlusRank U)
    (h : Generic F R) (hd : 5 ≤ Fintype.card I) :
    let j := (Fintype.card I-1)/2
    (∀ y ≠ 0, finrank K (relaxed L y) ≤ j) ∧
    ∃ y ≠ 0, defect L y = 0 ∧ finrank K (relaxed L y) = j := by
  have high (y : V) (hy : y ≠ 0) : finrank K (relaxed L y) ≤ (Fintype.card I-1)/2 := by
    obtain ⟨⟨a,x⟩,rfl⟩ := D.surjective hu y
    rw [D.weak_eq hu]
    exact weak_bound h hd a x (fun e => hy (by rw [e,map_zero]))
  obtain ⟨y,hy,hz,hl⟩ := D.gap ((Fintype.card I-1)/2) (by omega)
  exact ⟨high,y,hy,hz,le_antisymm (high y hy) hl⟩

end Gross
