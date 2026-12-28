import Gross.TwoSweeps

/-! The ranks of two overlapping rectangles are determined at the same time. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

lemma Compress.expand (e : Compress M A U (U \ P)) (hp : P ⊆ U) (hu : U ⊆ V) :
    Compress M A V (V \ P) := by
  intro y hy hz i hi
  by_cases hb : i ∈ P
  · apply e y hy _ i (hp hb)
    intro j hj
    exact hz _ (mem_sdiff.mpr ⟨hu (mem_sdiff.mp hj).1,(mem_sdiff.mp hj).2⟩)
  exact hz _ (mem_sdiff.mpr ⟨hi,hb⟩)

theorem reduced (hu : U ⊆ V) (ht : T ⊆ U) (hp : P ⊆ U)
    (hl : Compress Nᵀ V U (U \ T)) (hr : Compress N (V \ T) U (U \ P))
    (hg : Free F N (univ \ T) (univ \ P)) :
    (rect N V U).rank = min (#V-#T) (#U-#P) ∧
      (rect N U V).rank = min (#U-#T) (#V-#P) := by
  have ht' := ht.trans hu
  have hp' := hp.trans hu
  have sub (W D : Finset I) : W \ D ⊆ univ \ D :=
    sdiff_subset_sdiff (subset_univ W) (Subset.refl D)
  constructor
  · rw [← transpose_rank,(hl.expand ht hu).rank sdiff_subset hu,transpose_rank,
      hr.rank sdiff_subset (Subset.refl _),(hg.mono (sub V T) (sub U P)).full,
      card_sdiff_of_subset ht',card_sdiff_of_subset hp]
  · rw [← transpose_rank,hl.rank sdiff_subset (Subset.refl _),transpose_rank,
      (hr.expand hp hu).rank sdiff_subset (sdiff_subset_sdiff hu (Subset.refl T)),
      (hg.mono (sub U T) (sub V P)).full,card_sdiff_of_subset ht,card_sdiff_of_subset hp']

def allowed (z l r : ℕ) : Prop :=
  (r = 0 ∧ z < l) ∨ (0 < r ∧ l < z+r)

/-- Rational diagonal completion in the original field with witnesses
for every support coordinate and every external row. -/
theorem rectangles (hg : Generic F M) (hu : U ⊆ V) (hw : W ⊆ U) (z l r : ℕ)
    (hz : #V = #U + z) (ha : allowed z l r) (hs : bound z l r ≤ #W) :
    ∃ N, Delta W M N ∧ Hits N univ V U ∅ ∧
      (rect N V U).rank + max r (l-z) = #U ∧
      (rect N U V).rank + max r (l+z) = #V := by
  obtain ⟨T,D,L,ht,hl,hd,hf,hdw,he,hg',h⟩ :=
    prepare hg hu hw z l (need (z+r-l-1) r) hz hs
  have ht' := ht.trans hu
  have hv : #(V \ T) + l = #U + z := by
    have := card_le_card ht'
    rw [card_sdiff_of_subset ht']
    omega
  have hf' : need (#(V \ T)+r-#U-1) r ≤ #D := by
    rw [hf,show #(V \ T)+r-#U-1 = z+r-l-1 by omega]
  unfold allowed at ha
  obtain ⟨P,N,hp,hr,hD,hn,hc,hh⟩ :=
    finish hg' (sdiff_subset_sdiff (subset_univ V) (Subset.refl T))
      (hd.trans sdiff_subset) (hd.trans (sdiff_subset_sdiff hu (Subset.refl T))) r
      (by omega) hf'
  have hL := h N hD
  obtain ⟨h₁,h₂⟩ := reduced hu ht hp hL hc hn
  have htU := card_le_card ht
  have := card_le_card hp
  exact ⟨N,he.trans hD (Subset.refl W) hdw,
    restore hL ht hu hh,by omega,by omega⟩

end Gross.Sweep
