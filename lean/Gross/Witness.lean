import Gross.SupportSpace

/-! The active first coordinates and all external second coordinates are simultaneously nonzero. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

def Good (M : Matrix I I K) (V U : Finset I) (x : I → K) : Prop :=
  (∀ i ∈ U, x i ≠ 0) ∧ (∀ i, i ∉ V → (M *ᵥ x) i ≠ 0)

def observe (M : Matrix I I K) (U : Finset I) (i : I) : (I → K) →ₗ[K] K :=
  if i ∈ U then LinearMap.proj i else (LinearMap.proj i).comp M.mulVecLin

lemma witness [Infinite K] (hu : U ⊆ V) (hh : Hits M univ V U ∅)
    (hk : 0 < finrank K (space M V U)) :
    ∃ x ∈ space M V U, x ≠ 0 ∧ Good M V U x := by
  obtain ⟨x,hx,hne⟩ := findOutside (S := (⊥ : Submodule K (I → K)))
    (T := space M V U) (by rw [finrank_bot]; exact hk)
  obtain ⟨y,hy,hn,hd⟩ := detect univ (observe M U) (space M V U)
    ⟨x,hx,by simpa using hne⟩
  refine ⟨y,hy,hn,?_,?_⟩
  · intro i hi he
    obtain ⟨v,hv,hz,h'⟩ := hh.1 i hi (notMem_empty _)
    have h : observe M U i y = 0 := by rw [observe,if_pos hi]; exact he
    have e := hd i (mem_univ _) h v ⟨hv,hz⟩
    rw [observe,if_pos hi] at e
    exact h' e
  · intro i hi he
    obtain ⟨v,hv,hz,h'⟩ := hh.2 i (mem_univ i) hi
    have ho : i ∉ U := fun ht => hi (hu ht)
    have h : observe M U i y = 0 := by rw [observe,if_neg ho]; exact he
    have e := hd i (mem_univ _) h v ⟨hv,hz⟩
    rw [observe,if_neg ho] at e
    exact h' e

lemma good_weak (hu : U ⊆ V) (hx : v ∈ space M V U) (hg : Good M V U v) :
    relaxed (localPair M.mulVecLin) v = space M U V := by
  apply le_antisymm
  · intro y hy
    constructor
    · intro i hi
      have e : v i * (M *ᵥ y) i = (M *ᵥ v) i * y i := mem_relaxed.mp hy i
      rw [hx.1 i (fun t => hi (hu t)),zero_mul] at e
      exact (mul_eq_zero.mp e.symm).resolve_left (hg.2 i hi)
    · intro i hi
      have e : v i * (M *ᵥ y) i = (M *ᵥ v) i * y i := mem_relaxed.mp hy i
      rw [hx.2 i (hu hi),zero_mul] at e
      exact (mul_eq_zero.mp e).resolve_left (hg.1 i hi)
  · intro y hy
    apply mem_relaxed.mpr
    intro i
    change v i * (M *ᵥ y) i = (M *ᵥ v) i * y i
    by_cases hi : i ∈ U
    · rw [hy.2 i hi,mul_zero,hx.2 i (hu hi),zero_mul]
    rw [hx.1 i hi,zero_mul]
    by_cases hj : i ∈ V
    · rw [hx.2 i hj,zero_mul]
    rw [hy.1 i hj,mul_zero]

lemma good_fiber (hu : U ⊆ V) (hx : v ∈ space M V U) (hg : Good M V U v) :
    fiber (localPair M.mulVecLin) v = space M V U := by
  apply le_antisymm
  · intro y hy
    exact ⟨fun i hi => drops M v hy i (hx.1 i hi),fun i hi => by
      obtain ⟨a,ha⟩ := hy i
      have h : (M *ᵥ y) i = a * (M *ᵥ v) i := congrArg Prod.snd ha
      rw [h,hx.2 _ hi,mul_zero]⟩
  · intro y hy i
    by_cases hi : i ∈ V
    · by_cases h : i ∈ U
      · refine ⟨y i / v i,Prod.ext (div_mul_cancel₀ _ (hg.1 _ h)).symm ?_⟩
        change (M *ᵥ y) i = _ * (M *ᵥ v) i
        rw [hy.2 i hi,hx.2 i hi,mul_zero]
      refine ⟨0,Prod.ext ?_ ?_⟩
      · change y i = 0 * v i
        rw [hy.1 i h,zero_mul]
      change (M *ᵥ y) i = 0 * (M *ᵥ v) i
      rw [hy.2 i hi,zero_mul]
    have h : i ∉ U := fun t => hi (hu t)
    refine ⟨(M *ᵥ y) i / (M *ᵥ v) i,Prod.ext ?_ (div_mul_cancel₀ _ (hg.2 i hi)).symm⟩
    change y i = _ * v i
    rw [hy.1 i h,hx.1 i h,mul_zero]

end Gross.Sweep
