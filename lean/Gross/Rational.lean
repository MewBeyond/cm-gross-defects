import Gross.Witness
import Gross.Families

/-! Rational families with prescribed support and two exact nullities. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

def Exact (M : Matrix I I K) (V U : Finset I) (x : I → K) (k w : ℕ) : Prop :=
  x ≠ 0 ∧ (∀ i, x i ≠ 0 ↔ i ∈ U) ∧
  (∀ i, (x i = 0 ∧ (M *ᵥ x) i = 0) ↔ i ∈ V \ U) ∧
  defect (signed M.mulVecLin) (0,x) + 1 = k ∧
  finrank K (relaxed (signed M.mulVecLin) (0,x)) = w

def FamilyOn (M : Matrix I I K) (V U : Finset I) (k w : ℕ)
    (H : Submodule K (I → K)) : Prop :=
  finrank K H = k ∧ (∃ x ∈ H, Good M V U x) ∧
    ∀ x ∈ H, Good M V U x →
      Exact M V U x k w ∧ fiber (localPair M.mulVecLin) x = H

def Family (M : Matrix I I K) (V U : Finset I) (k w : ℕ) : Prop :=
  ∃ H : Submodule K (I → K), FamilyOn M V U k w H

lemma Delta.outside (e : Delta U M N) (x : I → K) {i : I} (hi : i ∉ U) :
    (N *ᵥ x) i = (M *ᵥ x) i := by
  rw [e.value,e i i (.inr hi),sub_self,zero_mul,add_zero]

lemma Delta.good (e : Delta U M N) (hu : U ⊆ V) (x : I → K)
    (h : Good M V U x) : Good N V U x :=
  ⟨h.1,fun i hi => by rw [e.outside x (fun t => hi (hu t))]; exact h.2 i hi⟩

variable [CharZero K]

lemma family_of_rectangles (hg : Generic F M) (hu : U ⊆ V)
    (hd : Delta U M N) (hh : Hits N univ V U ∅)
    {k w : ℕ} (hk : 0 < k)
    (hc : (rect N V U).rank + k = #U) (hw : (rect N U V).rank + w = #V) :
    FamilyOn M V U k w (space N V U) := by
  have he := Nat.add_left_cancel ((space_rank N V U).trans hc.symm)
  have hw' := Nat.add_left_cancel ((space_rank N U V).trans hw.symm)
  obtain ⟨x,hx,_,hx'⟩ := witness hu hh (by rwa [he])
  refine ⟨he,⟨x,hx,hd.symmetric.good hu x hx'⟩,?_⟩
  intro y hy h
  have h' := hd.good hu y h
  have hf : fiber (localPair M.mulVecLin) y = space N V U :=
    (le_antisymm (hd.fiber_le y) (hd.symmetric.fiber_le y)).trans (good_fiber hu hy h')
  have hl : relaxed (localPair M.mulVecLin) y = space N U V :=
    (le_antisymm (hd.weak_le y) (hd.symmetric.weak_le y)).trans (good_weak hu hy h')
  have hn : y ≠ 0 := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < #U by omega)
    exact fun e => h.1 i hi (congrFun e i)
  refine ⟨⟨hn,fun i => ⟨fun g => Classical.byContradiction fun e => g (hy.1 i e),h.1 i⟩,
    ?_,?_,?_⟩,hf⟩
  · intro i
    constructor
    · rintro ⟨h₁,h₂⟩
      exact mem_sdiff.mpr ⟨Classical.byContradiction fun g => h.2 i g h₂,fun g => h.1 i g h₁⟩
    · intro hi
      obtain ⟨hv,ho⟩ := mem_sdiff.mp hi
      exact ⟨hy.1 i ho,by rw [← hd.outside y ho]; exact hy.2 i hv⟩
  · rw [anti hg.injective hn,← size_fiber _ hn,hf,he]
  · rw [weak_anti hg.injective hn,hl,hw']

/-- No algebraic closure is required. V is the union of the support U
and the prescribed silent set. -/
theorem rational (hg : Generic F M) (hu : U ⊆ V) (z l r : ℕ)
    (hz : #V = #U + z) (ha : allowed z l r) (hs : bound z l r ≤ #U) :
    Family M V U (max r (l-z)) (max r (l+z)) := by
  obtain ⟨N,hd,hh,hc,hw⟩ := rectangles hg hu (Subset.refl U) z l r hz ha hs
  exact ⟨_,family_of_rectangles hg hu hd hh (by unfold allowed at ha; omega) hc hw⟩

theorem one_side (hg : Generic F M) (hu : U ⊆ V) (z k : ℕ)
    (hz : #V = #U + z) (hk : 0 < k) (hs : need (z+k-1) k ≤ #U) :
    Family M V U k (max k z) := by
  have h := rational hg hu z 0 k hz (.inr ⟨hk,by omega⟩) (by
    simpa [bound,demand,need] using hs)
  simpa using h

theorem no_silent (hg : Generic F M) (U : Finset I) (k : ℕ)
    (hk : 0 < k) (hs : (k-1)*2^k + 1 ≤ #U) :
    Family M U U k k := by
  have h := one_side hg (Subset.refl U) 0 k (by omega) hk (by
    rw [zero_add,threshold _ hk]
    exact hs)
  simpa using h

end Gross.Sweep
