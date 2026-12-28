import Gross.Obstruction
import Gross.Grow

/-! The rank bound follows from three explicit columns with a triangular
minor. The diagonal entries of the tested matrix are unrestricted. -/

noncomputable section
namespace Gross.RealNine

open Module Submodule Matrix
set_option autoImplicit false

abbrev Nine := Matrix Pos Pos ℝ
abbrev Column := Pos → ℝ

def frame (u v w : Column) : Frame := fun i => (u i,v i,w i)

lemma triangular (U : Submodule ℝ Column) (hd : 3 ≤ finrank ℝ U) :
    ∃ u ∈ U, ∃ v ∈ U, ∃ w ∈ U, minors (frame u v w) ≠ 0 := by
  have choose (V : Submodule ℝ Column) (h : 0 < finrank ℝ V) :
      ∃ u ∈ V, ∃ i, u i ≠ 0 := by
    obtain ⟨u,hu,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (show V ≠ ⊥ from fun he => by subst V; simp at h)
    exact ⟨u,hu,not_forall.mp (fun hh => hne (funext hh))⟩
  obtain ⟨u,hu,i,hi⟩ := choose U (by omega)
  let cut (i : Pos) (V : Submodule ℝ Column) :=
    V ⊓ LinearMap.ker (LinearMap.proj i : Column →ₗ[ℝ] ℝ)
  have step (i : Pos) (V : Submodule ℝ Column) :
      finrank ℝ V ≤ finrank ℝ (cut i V) + 1 := by
    simpa only [cut,Module.finrank_self] using
      cut_budget (LinearMap.proj i : Column →ₗ[ℝ] ℝ) V
  have h1 := step i U
  obtain ⟨v,hv,j,hj⟩ := choose (cut i U) (by omega)
  have h2 := step j (cut i U)
  obtain ⟨w,hw,k,hk⟩ := choose (cut j (cut i U)) (by omega)
  have hvi : v i = 0 := LinearMap.mem_ker.mp hv.2
  have hwi : w i = 0 := LinearMap.mem_ker.mp hw.1.2
  have hwj : w j = 0 := LinearMap.mem_ker.mp hw.2
  refine ⟨u,hu,v,hv.1,w,hw.1.1,fun he => ?_⟩
  have heq := act (frame u v w) i j k
  rw [he] at heq
  simp [frame,det,hvi,hwi,hwj,atom,hi,hj,hk] at heq

lemma equations_ker (A : Nine) (u v w : Column)
    (hu : u ∈ LinearMap.ker A.mulVecLin) (hv : v ∈ LinearMap.ker A.mulVecLin)
    (hw : w ∈ LinearMap.ker A.mulVecLin) :
    equations A (minors (frame u v w)) := by
  have u0 : A *ᵥ u = 0 := LinearMap.mem_ker.mp hu
  have v0 : A *ᵥ v = 0 := LinearMap.mem_ker.mp hv
  have w0 : A *ᵥ w = 0 := LinearMap.mem_ker.mp hw
  intro i j
  simp_rw [act]
  let X := frame u v w
  have e : (∑ k, A i k * det (X i) (X j) (X k)) =
      det (X i) (X j) ((A *ᵥ u) i,(A *ᵥ v) i,(A *ᵥ w) i) := by
    simp only [Matrix.mulVec,dotProduct,det,X,frame,Finset.mul_sum,
      ← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  simpa [u0,v0,w0,det] using e

theorem seven {M : Data} {ps : List Relation} {s : List Square} {ls : List Multiplier}
    (hv : validates M ps s ls) (A : Nine) (ha : near M A) : 7 ≤ A.rank := by
  by_contra hn
  have e : A.rank + finrank ℝ (LinearMap.ker A.mulVecLin) = 9 := by
    simpa [Pos] using A.mulVecLin.finrank_range_add_finrank_ker
  have hh : 3 ≤ finrank ℝ (LinearMap.ker A.mulVecLin) := by omega
  obtain ⟨u,hu,v,hv',w,hw,hne⟩ := triangular (LinearMap.ker A.mulVecLin) hh
  exact hne (obstruction hv ha _ (equations_ker A u v w hu hv' hw))

end Gross.RealNine
