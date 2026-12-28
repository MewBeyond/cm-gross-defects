import Gross.SweepStep

/-! Eliminating a specified number of columns while reserving entries for the other side. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

theorem Free.sweep (hg : Free F M A C) (b k f : ℕ)
    (ha : V ⊆ A) (hc : U ⊆ C) (hv : D ⊆ V) (hu : D ⊆ U)
    (hd : demand b k f ≤ #D) (he : #V + k = #U + b + 1) :
    ∃ P Q N, P ⊆ U ∧ Q ⊆ D ∧ Disjoint P Q ∧ #P = k ∧ #Q = f ∧
      Delta D M N ∧ Free F N A (C \ P) ∧ Stable N A V U P Q k := by
  induction k generalizing M C D U with
  | zero =>
    have h : f ≤ #D := by simpa [demand,need] using hd
    obtain ⟨Q,hq,hf⟩ := exists_subset_card_eq h
    refine ⟨∅,Q,M,empty_subset _,hq,disjoint_empty_left _,card_empty,hf,fun _ _ _ => rfl,
      by simpa using hg,?_⟩
    intro L _
    rw [sdiff_empty]
    exact ⟨fun _ _ e => e,fun e => (Nat.lt_irrefl 0 e).elim⟩
  | succ k ih =>
    obtain ⟨R,B,hr,hb,hn,hbr,hk,ht⟩ := partition_step hv hu hd he
    obtain ⟨p,hp⟩ := hn
    have hpr := Finset.disjoint_left.mp hbr hp
    have hpu := hu (hb hp)
    have hw : B ⊆ U \ R := fun i hi =>
      mem_sdiff.mpr ⟨hu (hb hi),Finset.disjoint_left.mp hbr hi⟩
    obtain ⟨N,v,hb',hg',hou,hnv,hz,hn',ho⟩ :=
      hg.pick ha hc (hb.trans hv) hw sdiff_subset ht hp
    have hru : R ⊆ U.erase p := fun i hi =>
      mem_erase.mpr ⟨fun e => hpr (e ▸ hi),hu (hr hi)⟩
    obtain ⟨P,Q,L,hp',hq,hd',he',hf,hR,hl,hs⟩ :=
      ih hg' (erase_subset_erase p hc) (hr.trans hv) hru hk.ge (by
        have := card_pos.mpr (show U.Nonempty from ⟨p,hpu⟩)
        rw [card_erase_of_mem hpu]
        omega)
    have hnp : p ∉ P := fun e => (mem_erase.mp (hp' e)).1 rfl
    refine ⟨insert p P,Q,L,insert_subset hpu (hp'.trans (erase_subset _ _)),hq.trans hr,
      ?_,by rw [card_insert_of_notMem hnp,he'],hf,hb'.trans hR hb hr,
      by rw [erase_diff]; exact hl,?_⟩
    · apply Finset.disjoint_left.mpr
      intro i hi hiq
      rcases mem_insert.mp hi with e | ht'
      · exact hpr (e ▸ hq hiq)
      exact Finset.disjoint_left.mp hd' ht' hiq
    apply stable_step hou hnv hz hn' ho hR hq hpr hs
    intro h
    apply eq_of_subset_of_card_le hq
    simpa [h,demand,need,hf] using hk.le

/-- A short final block needs no further entries when a generic
rectangle already has the desired nullity. -/
lemma Free.wide_hits (hg : Free F M A C) (ha : V ⊆ A) (hc : U ⊆ C)
    (hd : #V < #U) : Hits M A V U ∅ := by
  have witness (p : I) (hp : p ∈ U) :
      ∃ v, OnSet U v ∧ Zeros M V v ∧ v p ≠ 0 ∧ ∀ i ∈ A, i ∉ V → (M *ᵥ v) i ≠ 0 := by
    obtain ⟨W,hw,hm⟩ := exists_subset_card_eq
      (show #V ≤ #(U.erase p) by rw [card_erase_of_mem hp]; omega)
    have hpw : p ∉ W := fun e => (mem_erase.mp (hw e)).1 rfl
    have ht := insert_subset hp (hw.trans (erase_subset p U))
    have hs : #(insert p W) = #V + 1 := by rw [card_insert_of_notMem hpw,hm]
    obtain ⟨v,h,hv,hz⟩ := (hg.mono ha (ht.trans hc)).relation
      hs (mem_insert_self p W)
    have hr := hg.exchange ∅ ha (ht.trans hc) hs (mem_insert_self p W) h hv hz
    refine ⟨v,h.mono ht,hz,by rw [hv]; exact one_ne_zero,fun i hi hi' => ?_⟩
    exact hr.ne_zero (.inr (.inr ⟨i,mem_sdiff.mpr ⟨hi,hi'⟩⟩))
  constructor
  · intro i hi _
    obtain ⟨v,h,hz,hv,_⟩ := witness i hi
    exact ⟨v,h,hz,hv⟩
  · intro i hi hi'
    obtain ⟨p,hp⟩ := card_pos.mp (show 0 < #U by omega)
    obtain ⟨v,h,hz,_,ho⟩ := witness p hp
    exact ⟨v,h,hz,ho i hi hi'⟩

end Gross.Sweep
