import Gross.SupplyEntry

/-! Confinement of a positive fibre to the supplied columns.
All changes of basis on the source are represented by Q. -/

noncomputable section
namespace Gross.Supply

open Module Submodule Matrix Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 750000

variable {K F I J : Type} [Field K] [Field F] [Algebra F K] [Fintype I] [Fintype J]
    {A : Matrix I I K} {Q : Matrix J I K} {D : Matrix I J K} {x y : I → K}

lemma contradiction_of_rows {j : J}
    (hA : ∀ i r, A i r ∈ known F ∅) (hQ : ∀ b i, Q b i ∈ known F ∅)
    (hx : ∀ r, x r ∈ known F ∅)
    (hg : AlgebraicIndependent F (fun a : I × J => D a.1 a.2))
    (hf : y ∈ fiber (localPair (A + D * Q).mulVecLin) x) (hy : y ≠ 0)
    (hn : ∀ i, y i ≠ 0 → x i * (Q *ᵥ y) j - y i * (Q *ᵥ x) j ≠ 0) : False := by
  obtain ⟨p,hp⟩ : ∃ p, y p ≠ 0 := Function.ne_iff.mp hy
  have hp' : (y p)⁻¹ ≠ 0 := inv_ne_zero hp
  refine save_one (j := j) (p := p) (y := (y p)⁻¹ • y) ?_ hA hQ hx hg
    (Submodule.smul_mem _ _ hf) ?_
  · exact inv_mul_cancel₀ hp
  intro i hi
  have hi' : y i ≠ 0 := fun e => hi (by simp [e])
  rw [mulVec_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
  convert mul_ne_zero hp' (hn i hi') using 1
  ring

/-- If a projected coordinate is nonzero, the whole fibre is a line. -/
theorem outside {j : J}
    (hA : ∀ i r, A i r ∈ known F ∅) (hQ : ∀ b i, Q b i ∈ known F ∅)
    (hx : ∀ r, x r ∈ known F ∅)
    (hg : AlgebraicIndependent F (fun a : I × J => D a.1 a.2))
    (hn : (Q *ᵥ x) j ≠ 0) :
    defect (localPair (A + D * Q).mulVecLin) x = 0 := by
  have hx' : x ≠ 0 := fun h => hn (by simp [h])
  apply (defect_zero_iff hx').mpr
  intro y hy
  let t := (Q *ᵥ y) j / (Q *ᵥ x) j
  let z := y - t • x
  have hz : z ∈ fiber (localPair (A + D * Q).mulVecLin) x :=
    Submodule.sub_mem _ hy (Submodule.smul_mem _ _ (Gross.self_mem _ _))
  have he : (Q *ᵥ z) j = 0 := by
    simp only [z,t,mulVec_sub,mulVec_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    rw [div_mul_cancel₀ _ hn,sub_self]
  refine ⟨t,sub_eq_zero.mp ?_⟩
  by_contra h
  apply contradiction_of_rows (j := j) hA hQ hx hg hz h
  intro i hi
  rw [he,mul_zero,zero_sub]
  exact neg_ne_zero.mpr (mul_ne_zero hi hn)

/-- Once x is supplied, no vector in its exact fibre can escape. -/
theorem inside (hA : ∀ i r, A i r ∈ known F ∅) (hQ : ∀ b i, Q b i ∈ known F ∅)
    (hx : ∀ r, x r ∈ known F ∅)
    (hg : AlgebraicIndependent F (fun a : I × J => D a.1 a.2))
    (he : Q *ᵥ x = 0) :
    fiber (localPair (A + D * Q).mulVecLin) x ≤ LinearMap.ker Q.mulVecLin := by
  intro y hy
  rw [LinearMap.mem_ker]
  change Q *ᵥ y = 0
  funext j
  by_contra h
  have h' : (Q *ᵥ y) j ≠ 0 := h
  have ny : y ≠ 0 := fun eq => h' (by simp [eq])
  apply contradiction_of_rows (j := j) hA hQ hx hg hy ny
  intro i hi
  have hx' : x i ≠ 0 := fun e => hi (drops _ _ hy i e)
  rw [he,Pi.zero_apply,mul_zero,sub_zero]
  exact mul_ne_zero hx' h'

/-- No rank assumptions on Q and no full-support assumption on x. -/
theorem confined (hA : ∀ i r, A i r ∈ known F ∅) (hQ : ∀ b i, Q b i ∈ known F ∅)
    (hx : ∀ r, x r ∈ known F ∅)
    (hg : AlgebraicIndependent F (fun a : I × J => D a.1 a.2))
    (h : 0 < defect (localPair (A + D * Q).mulVecLin) x) :
    fiber (localPair (A + D * Q).mulVecLin) x ≤ LinearMap.ker Q.mulVecLin := by
  apply inside hA hQ hx hg
  funext j
  by_contra hj
  exact (ne_of_gt h) (outside (j := j) hA hQ hx hg hj)

end Gross.Supply
