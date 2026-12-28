import Gross.Links

/-! Counting the two marginals when a link is usable in either direction. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Finset

variable {S T K F : Type} [Fintype S] [Field K] [Field F] [Algebra F K]
  {a b : S → K} {p : S} {α β γ n m : ℕ}

theorem fill {u : T → K} {v : S → K} (hu : Fits F u n)
    (D : Finset S) (hs : m+#D = Fintype.card S)
    (h : ∀ W : Subfield K, known F ∅ ≤ W → (∀ i, u i ∈ W) → ∀ i ∈ D, v i ∈ W) :
    Fits F (Sum.elim u v) (n+m) := by
  obtain ⟨J,inst,g,hg,he⟩ := hu
  letI := inst
  let f : J ⊕ ↥(univ \ D) → K := Sum.elim g (fun i => v i)
  let W := known F (Set.range f)
  have hu' (i) : u i ∈ W := by
    apply known_mono _ (he i)
    rintro _ ⟨j,rfl⟩
    exact ⟨.inl j,rfl⟩
  refine ⟨_,inferInstance,f,?_,?_⟩
  · rw [Fintype.card_sum,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]
    omega
  · rintro (i|i)
    · exact hu' i
    by_cases hi : i ∈ D
    · exact h W (known_mono (Set.empty_subset _)) hu' i hi
    exact known_mem F ⟨.inr ⟨i,mem_sdiff.mpr ⟨mem_univ _,hi⟩⟩,rfl⟩

omit [Fintype S] in
theorem fits_swap (h : Fits F (Sum.elim b a) n) : Fits F (Sum.elim a b) n := by
  obtain ⟨J,inst,g,hg,he⟩ := h
  refine ⟨J,inst,g,hg,?_⟩
  rintro (i|i)
  · exact he (.inr i)
  · exact he (.inl i)

namespace Links

variable (d : Links p)
def cut : Finset S := insert p (d.B \ d.C)
def fixed : Finset S := d.cut \ d.H
def paired : Finset S := d.A ∪ univ.image d.j

omit [Fintype S] in
lemma cut_size : #d.cut = #d.B - #d.C + 1 := by
  have h : p ∉ d.B \ d.C := fun h => d.anchor (mem_sdiff.mp h).1
  rw [cut,card_insert_of_notMem h,card_sdiff_of_subset d.sub']

omit [Fintype S] in
lemma sub_cut : d.H ⊆ d.cut := by
  intro i hi
  exact mem_insert_of_mem (mem_sdiff.mpr ⟨d.sub hi,fun h => d.apart i h hi⟩)

omit [Fintype S] in
lemma paired_size : #d.paired = #d.A + #d.H := by
  have hd : Disjoint d.A (univ.image d.j) := by
    rw [Finset.disjoint_left]
    intro i hi e
    obtain ⟨j,_,rfl⟩ := mem_image.mp e
    exact d.skip j hi
  rw [paired,card_union_of_disjoint hd,card_image_of_injective _ d.hj,card_univ,
    Fintype.card_coe]

lemma direction (h : d.constrained F a b) (hp : b p = 1)
    (hw : β+#d.fixed = Fintype.card S) : Fits F b β := by
  obtain ⟨_,t,_,_,he⟩ := h
  apply fits_free (fun i : d.fixed => i.val) Subtype.val_injective
  · rintro ⟨i,hi⟩
    obtain ⟨h,h'⟩ := mem_sdiff.mp hi
    rcases mem_insert.mp h with rfl|h
    · exact hp.symm ▸ (known F ∅).one_mem
    obtain ⟨hb,hc⟩ := mem_sdiff.mp h
    simpa [tag,h'] using he i hb hc
  · rw [Fintype.card_coe,hw]

lemma forward (h : d.constrained F a b) (hp : b p = 1)
    (ha : Fits F a α) (hw : m+#d.cut = Fintype.card S) :
    Fits F (Sum.elim a b) (α+m) := by
  obtain ⟨_,t,ht,_,he⟩ := h
  apply fill ha d.cut hw
  intro W hW h' i hi
  rcases mem_insert.mp hi with rfl|hi
  · exact hp.symm ▸ W.one_mem
  obtain ⟨hb,hc⟩ := mem_sdiff.mp hi
  have htag : tag d.j a i ∈ W := by
    unfold tag
    split
    · exact h' _
    · exact W.zero_mem
  exact sub_add_cancel (b i) (t * tag d.j a i) ▸
    W.add_mem (hW (he i hb hc)) (W.mul_mem (hW ht) htag)

lemma backward (h : d.constrained F a b) (hb : Fits F b β)
    (hw : m+#d.paired = Fintype.card S) :
    Fits F (Sum.elim a b) (β+m) := by
  obtain ⟨ha,t,ht,ht',he⟩ := h
  apply fits_swap
  apply fill hb d.paired hw
  intro W hW h' i hi
  rcases mem_union.mp hi with h|h
  · exact hW (ha i h)
  obtain ⟨j,_,rfl⟩ := mem_image.mp h
  have hj : b j.val - t * a (d.j j) ∈ W := by
    have e := hW (he _ (d.sub j.2) (fun h => d.apart _ h j.2))
    simpa [tag,j.2] using e
  have e := W.div_mem (W.sub_mem (h' j.val) hj) (hW ht)
  rwa [sub_sub_cancel,mul_comm t,mul_div_cancel_right₀ _ ht'] at e

end Links

end Gross.Spectrum
