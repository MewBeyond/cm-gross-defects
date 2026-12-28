import Gross.CompressedRanks
import Gross.DualBounds

/-! Supported nullspaces. Subtracting a diagonal preserves both kinds of local equation. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

def space (M : Matrix I I K) (V U : Finset I) : Submodule K (I → K) where
  carrier := {x | OnSet U x ∧ Zeros M V x}
  zero_mem' := ⟨fun _ _ => rfl,fun i _ => by rw [Matrix.mulVec_zero]; rfl⟩
  add_mem' := by
    rintro x y ⟨h,h'⟩ ⟨g,g'⟩
    exact ⟨fun i hi => by rw [Pi.add_apply,h i hi,g i hi,add_zero],
      fun i hi => by rw [Matrix.mulVec_add,Pi.add_apply,h' i hi,g' i hi,add_zero]⟩
  smul_mem' := by
    rintro c x ⟨h,h'⟩
    exact ⟨fun i hi => by rw [Pi.smul_apply,h i hi,smul_zero],
      fun i hi => by rw [Matrix.mulVec_smul,Pi.smul_apply,h' i hi,smul_zero]⟩

def spaceEquiv (M : Matrix I I K) (V U : Finset I) :
    space M V U ≃ₗ[K] LinearMap.ker (rect M V U).mulVecLin where
  toFun x := ⟨fun i => x.val i,(rect_kernel _).mpr (by
    have h : extend U (fun i : U => x.val i) = x.val := by
      funext i
      by_cases hi : i ∈ U
      · exact dif_pos hi
      exact (dif_neg hi).trans (x.2.1 i hi).symm
    rw [h]
    exact x.2.2)⟩
  invFun u := ⟨extend U u.val,extend_on _ _,(rect_kernel _).mp u.2⟩
  left_inv x := Subtype.ext (by
    funext i
    change extend U (fun j : U => x.val j) i = x.val i
    by_cases hi : i ∈ U
    · exact dif_pos hi
    exact (dif_neg hi).trans (x.2.1 i hi).symm)
  right_inv y := Subtype.ext (funext (extend_sub y.val))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma space_rank (M : Matrix I I K) (V U : Finset I) :
    (rect M V U).rank + finrank K (space M V U) = #U := by
  rw [(spaceEquiv M V U).finrank_eq,Matrix.rank,
    LinearMap.finrank_range_add_finrank_ker,finrank_pi,Fintype.card_coe]

lemma Delta.value (e : Delta U M N) (x : I → K) (i : I) :
    (N *ᵥ x) i = (M *ᵥ x) i + (N i i - M i i) * x i := by
  have he : (∑ j ∈ univ.erase i, N i j * x j) = ∑ j ∈ univ.erase i, M i j * x j :=
    sum_congr rfl fun j hj => by rw [e i j (.inl (mem_erase.mp hj).1.symm)]
  change (∑ j, N i j * x j) = (∑ j, M i j * x j) + _
  rw [← sum_erase_add _ _ (mem_univ i),← sum_erase_add _ (fun j => M i j * x j) (mem_univ i),he]
  ring

omit [Fintype I] [Field K] in
lemma Delta.symmetric (e : Delta U M N) : Delta U N M :=
  fun i j h => (e i j h).symm

lemma Delta.fiber_le (e : Delta U M N) (x : I → K) :
    fiber (localPair M.mulVecLin) x ≤ fiber (localPair N.mulVecLin) x := by
  intro y hy i
  obtain ⟨a,ha⟩ := hy i
  have hy' : y i = a * x i := congrArg Prod.fst ha
  have h' : (M *ᵥ y) i = a * (M *ᵥ x) i := congrArg Prod.snd ha
  refine ⟨a,Prod.ext hy' ?_⟩
  change (N *ᵥ y) i = a * (N *ᵥ x) i
  rw [e.value,e.value,h',hy']
  ring

lemma Delta.weak_le (e : Delta U M N) (x : I → K) :
    relaxed (localPair M.mulVecLin) x ≤ relaxed (localPair N.mulVecLin) x := by
  intro y hy
  apply mem_relaxed.mpr
  intro i
  have h : x i * (M *ᵥ y) i = (M *ᵥ x) i * y i := mem_relaxed.mp hy i
  change x i * (N *ᵥ y) i = (N *ᵥ x) i * y i
  rw [e.value,e.value]
  linear_combination h

end Gross.Sweep
