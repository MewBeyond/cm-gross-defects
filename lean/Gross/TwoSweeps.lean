import Gross.Sweep

/-! Compress rows first, then columns. The last block detects every required coordinate. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

/-- A bound for l left pivots followed by r right pivots on a
support with z extra rows and columns. -/
def bound (z l r : ℕ) : ℕ := demand (z+l-1) l (need (z+r-l-1) r)

theorem prepare (hg : Generic F M) (hu : U ⊆ V) (hw : W ⊆ U) (z l f : ℕ)
    (hz : #V = #U + z) (hs : demand (z+l-1) l f ≤ #W) :
    ∃ T D N, T ⊆ U ∧ #T = l ∧ D ⊆ U \ T ∧ #D = f ∧
      D ⊆ W ∧ Delta W M N ∧ Free F N (univ \ T) univ ∧
      ∀ L, Delta D N L → Compress Lᵀ V U (U \ T) := by
  have h := generic_all hg
  by_cases hl : l = 0
  · subst l
    obtain ⟨D,hD,hf⟩ := exists_subset_card_eq (show f ≤ #W by simpa [demand,need] using hs)
    refine ⟨∅,D,M,empty_subset _,card_empty,by simpa using hD.trans hw,hf,hD,fun _ _ _ => rfl,
      by simpa using h,?_⟩
    intro L _
    rw [sdiff_empty]
    exact fun _ _ e => e
  obtain ⟨T,D,N,hT,hD,ht,hl',hf,he,hg',h'⟩ :=
    h.transpose.sweep (z+l-1) l f (subset_univ V) (subset_univ U) (hw.trans hu)
      hw hs (by omega)
  refine ⟨T,D,Nᵀ,hT,hl',fun i hi => mem_sdiff.mpr ⟨hw (hD hi),
    fun g => Finset.disjoint_left.mp ht g hi⟩,hf,hD,he.transpose,hg'.transpose,?_⟩
  intro L e
  exact (h' _ e.transpose).1

theorem finish (hg : Free F M A univ) (ha : V ⊆ A)
    (hd : D ⊆ U) (hv : D ⊆ V) (r : ℕ)
    (hr : r = 0 ∧ #V < #U ∨ 0 < r ∧ #U < #V+r)
    (hc : need (#V+r-#U-1) r ≤ #D) :
    ∃ P N, P ⊆ U ∧ #P = r ∧ Delta D M N ∧ Free F N A (univ \ P) ∧
      Compress N V U (U \ P) ∧ Hits N A V U ∅ := by
  rcases hr with ⟨rfl,he⟩|⟨rpos,he⟩
  · refine ⟨∅,M,empty_subset _,card_empty,fun _ _ _ => rfl,by simpa using hg,
      ?_,hg.wide_hits ha (subset_univ U) he⟩
    rw [sdiff_empty]
    exact fun _ _ e => e
  obtain ⟨P,Q,N,hp,_,_,hp',hq,h,hg',hs⟩ :=
    hg.sweep (#V+r-#U-1) r 0 ha (subset_univ U) hv hd (by simpa [demand] using hc) (by omega)
  have e := card_eq_zero.mp hq
  subst Q
  have hm := hs N fun _ _ _ => rfl
  exact ⟨P,N,hp,hp',h,hg',hm.1,hm.2 rpos⟩

/-- Deleted rows vanish automatically for a vector supported on U. -/
lemma complete (hl : Compress Nᵀ V U (U \ T)) (ht : T ⊆ U) (hu : U ⊆ V)
    (h : OnSet U v) (hz : Zeros N (V \ T) v) : Zeros N V v := by
  have hm : Zeros N U v := hl v (h.mono hu) fun i hi =>
    hz _ (mem_sdiff.mpr ⟨hu (mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2⟩)
  intro i hi
  by_cases hs : i ∈ T
  · exact hm _ (ht hs)
  exact hz _ (mem_sdiff.mpr ⟨hi,hs⟩)

lemma restore (hl : Compress Nᵀ V U (U \ T)) (ht : T ⊆ U) (hu : U ⊆ V)
    (H : Hits N (univ \ T) (V \ T) U ∅) : Hits N univ V U ∅ := by
  constructor
  · intro i hi he
    obtain ⟨v,hv,hz,hn⟩ := H.1 i hi he
    exact ⟨v,hv,complete hl ht hu hv hz,hn⟩
  · intro i hi he
    have hi' : i ∉ T := fun h => he (hu (ht h))
    obtain ⟨v,hv,hz,hn⟩ := H.2 i (mem_sdiff.mpr ⟨hi,hi'⟩) (fun h => he (mem_sdiff.mp h).1)
    exact ⟨v,hv,complete hl ht hu hv hz,hn⟩

end Gross.Sweep
