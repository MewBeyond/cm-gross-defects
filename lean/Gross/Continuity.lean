import Gross.Stratum

/-! The remaining restrictions stay nonzero on an open neighborhood of the initial point. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Matrix Finset Filter
open scoped Topology

variable {I K : Type} [NontriviallyNormedField K] [Fintype I]
    {R : Matrix I I K} {x : I → K}

omit [Fintype I] in
lemma pad_continuous (x : I → K) : Continuous (Gross.pad x) := by
  apply continuous_pi
  intro i
  by_cases h : x i ≠ 0
  · simpa only [Gross.pad,dif_pos h] using
      (continuous_apply (⟨i,h⟩ : Active x) : Continuous (fun v : Active x → K => v ⟨i,h⟩))
  simp only [Gross.pad,dif_neg h]
  exact continuous_const

lemma stable [CompleteSpace K] (R : Matrix I I K) (x : I → K)
    {V : Set (I → K)} (hV : V ∈ 𝓝 x) :
    ∃ W : Set ((Active x → K) × (Active x → K)), W ∈ 𝓝 (ratio R x,keep x x) ∧
      ∀ (a v : Active x → K), (a,v) ∈ W → v ∈ solution (block R x) a →
      (∀ i, v i ≠ 0) → Gross.pad x v ∈ V ∧ same R x (Gross.pad x v) := by
  let S := {y | ∀ i, R.mulVecLin x i ≠ 0 → R.mulVecLin y i ≠ 0}
  have hS : S ∈ 𝓝 x := by
    apply eventually_all.mpr
    intro i
    by_cases h : R.mulVecLin x i = 0
    · exact Eventually.of_forall fun _ he => (he h).elim
    exact ((continuous_apply i).comp R.mulVecLin.continuous_of_finiteDimensional).continuousAt
      |>.eventually_ne h |>.mono fun _ hy _ => hy
  have e : Gross.pad x (keep x x) = x := by
    funext i
    by_cases h : x i = 0 <;> simp [Gross.pad,keep,h]
  let f := fun u : (Active x → K) × (Active x → K) => Gross.pad x u.2
  have hf : Continuous f := (pad_continuous x).comp continuous_snd
  refine ⟨f ⁻¹' (V ∩ S),hf.continuousAt (by
    change V ∩ S ∈ 𝓝 (Gross.pad x (keep x x))
    rw [e]
    exact inter_mem hV hS),?_⟩
  intro a v h hv hn
  let y := Gross.pad x v
  have ht : y ∈ S := h.2
  have h0 (i) (hi : x i = 0) : y i = 0 := by simp [y,Gross.pad,hi]
  have h1 (i) (hi : x i ≠ 0) : y i ≠ 0 := by
    simpa only [y,Gross.pad,dif_pos hi] using hn ⟨i,hi⟩
  have he (i) (hi : x i = 0) (ht : R.mulVecLin x i = 0) : R.mulVecLin y i = 0 := by
    rw [← row_restrict R x h0 i]
    have he (j : Active x) : y j = v j := congrFun (keep_pad x v) j
    simp_rw [he]
    exact solve.mp hv (.inr ⟨i,hi,ht⟩)
  refine ⟨h.1,fun i => ⟨h1 i,fun z t => z (h0 i t)⟩,fun i => ⟨?_,?_⟩⟩
  · exact fun z => ⟨h0 i z.1,he i z.1 z.2⟩
  · exact fun z => ⟨Classical.byContradiction fun t => h1 i t z.1,
      Classical.byContradiction fun t => ht i t z.2⟩

end Gross.Spectrum
