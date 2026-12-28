import Gross.Selections
import Gross.Simultaneous
import Mathlib.Topology.Instances.Matrix

/-! Choose a square minor and solve for the coefficients over any subfield. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter
open scoped Topology

namespace Entries

variable {I J K : Type} [Fintype I] [Fintype J]

def square [Field K] (M : Matrix I J K) (r : J → I) : Matrix J J K :=
  Matrix.of (fun j i => M (r i) j)

section
variable [Field K] {M : Matrix I J K} {r : J → I}

theorem pick (h : ∀ a : J → K, (∀ i, (∑ j, a j * M i j) = 0) → ∀ j, a j = 0) :
    ∃ r : J → I, IsUnit (square M r) := by
  let L := Mᵀ.vecMulLinear
  have ht (W : Submodule K (J → K)) (_ : W ≤ ⊤)
      (hz : ∀ a ∈ W, ∀ i ∈ (univ : Finset I), L a i = 0) : finrank K W ≤ 0 := by
    suffices W = ⊥ by rw [this,finrank_bot]
    exact eq_bot_iff.mpr fun a ha => (Submodule.mem_bot K).mpr
      (funext (h a fun i => hz a ha i (mem_univ i)))
  obtain ⟨A,W,_,hc,hw,he⟩ := Spectrum.select ⊤ L univ (Fintype.card J) 0
    (by rw [finrank_top,finrank_pi,zero_add]) ht
  rw [finrank_top,finrank_pi] at hw
  have hz : W = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  let e := Fintype.equivOfCardEq (show Fintype.card J = Fintype.card A by
    rw [Fintype.card_coe,hc])
  let v := fun j => (e j).val
  refine ⟨v,vecMul_injective_iff_isUnit.mp ?_⟩
  change Function.Injective (square M v).vecMulLinear
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro a ha
  apply (Submodule.mem_bot K).mp
  rw [← hz,he]
  refine ⟨mem_top,?_⟩
  intro i hi
  obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
  have hh : v j = i := congrArg Subtype.val hj
  rw [← hh]
  exact congrFun ha j

omit [Fintype I] in
theorem solve (hu : IsUnit (square M r)) (W : Subfield K) (a : J → K)
    (h : ∀ i j, M (r i) j ∈ W) (hb : ∀ i, (∑ j, a j * M (r i) j) ∈ W) :
    ∀ j, a j ∈ W := by
  let D : Matrix J J K := Matrix.of fun _ j => a j
  intro j
  exact Simultaneous.descent W D _ hu (fun u i => h i u) (fun _ i => hb i) j j

end

omit [Fintype I] in
theorem persists [NontriviallyNormedField K] {X : Type} [TopologicalSpace X] {x : X}
    {M : X → Matrix I J K} (hc : ∀ i j, Continuous fun y => M y i j)
    {r : J → I} (h : IsUnit (square (M x) r)) :
    ∀ᶠ y in 𝓝 x, IsUnit (square (M y) r) := by
  have he : Continuous fun y => square (M y) r := continuous_matrix fun j i => hc (r i) j
  simp only [isUnit_iff_isUnit_det,isUnit_iff_ne_zero] at h ⊢
  exact he.matrix_det.continuousAt.eventually_ne h

end Entries
end Gross.Spectrum
