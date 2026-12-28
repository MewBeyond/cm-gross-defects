import Gross.EntryRows

/-! Rational recovery uses only fixed entries of the original matrix.
The list does not contain any decomposition coefficient. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter
open scoped Topology

open CrossBlock Entries

namespace Index

variable {S Z J H K : Type} [Fintype S] [Fintype J] [Fintype H]
    (d : Index S J H) (u : J → S ⊕ Z) (r : H → J ⊕ Z)

abbrev Kept (Z : Type) :=
  (((J ⊕ Z) × H) ⊕ (spare d.g × H)) ⊕ ((Z × J) ⊕ (d.Marks × J))

def colKey (i : J ⊕ Z) (s : S) : Keys S Z :=
  Sum.elim (fun j => .inl (.inl s,d.f j)) (fun z => .inr (z,s)) i

def stored : d.Kept Z → Keys S Z :=
  Sum.elim
    (Sum.elim (fun a => d.colKey a.1 (d.g a.2)) (fun a => d.colKey (r a.2) a.1))
    (Sum.elim (fun a => .inl (.inr a.1,d.f a.2)) (fun a => .inl (u a.2,a.1)))

variable [Field K] (x : d.Data Z → K) (W : Subfield K)

lemma entry (hs : ∀ i, d.slope x i ∈ W) {i : S ⊕ Z} {s : S}
    (h : d.output x (.inl (i,s)) ∈ W) : d.vert x i s ∈ W := by
  have ht : (if i = .inl s then d.slope x s else 0) ∈ W := by
    split
    · exact hs _
    · exact W.zero_mem
  simpa only [output,Sum.elim_inl,add_sub_cancel_right] using W.sub_mem h ht

lemma at_key (hs : ∀ i, d.slope x i ∈ W) {i : J ⊕ Z} {s : S}
    (h : d.output x (d.colKey i s) ∈ W) :
    slice (d.horiz x) d.f i s ∈ W := by
  cases i with
  | inl j => exact d.entry x W hs (i := .inl s) (s := d.f j) h
  | inr z => exact h

lemma reconstruct
    (hu : IsUnit (square (d.left x) u)) (hr : IsUnit (square (d.rightPart x) r))
    (hs : ∀ i, d.slope x i ∈ W) (hv : ∀ i, d.vector x i ∈ W)
    (h : ∀ i, d.output x (d.stored u r i) ∈ W) :
    ∀ i, d.output x i ∈ W := by
  have h₁ (i : J ⊕ Z) (j : H) : slice (d.horiz x) d.f i (d.g j) ∈ W :=
    d.at_key x W hs (h (.inl (.inl (i,j))))
  have h₂ (i : ↥(spare d.g)) (j : H) : d.dual x i j ∈ W := by
    apply Entries.solve hr W (d.dual x i) (fun a b => h₁ _ _) _ j
    intro a
    change (∑ b, d.dual x i b * d.horiz x (Sum.map d.f id (r a)) (d.g b)) ∈ W
    rw [d.horizontal]
    exact d.at_key x W hs (i := r a) (s := i) (h (.inl (.inr (i,a))))
  have h₃ (i : S ⊕ Z) (j : J) : d.vert x i (d.f j) ∈ W := by
    obtain ⟨hl,_⟩ := CrossBlock.recover (d.vert x) (d.horiz x) d.f d.g
      (d.coef x) (d.dual x) (fun _ _ => rfl) (d.horizontal x) ∅ W (by
        rintro ((⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩|⟨a,b⟩)
        · exact h₁ a b
        · exact h₂ a b
        · exact d.entry x W hs (h (.inr (.inl (a,b))))
        · exact (notMem_empty a.val a.2).elim)
    exact hl (.inl (i,j))
  have h₄ (i : d.Marks) (j : J) : d.coef x i j ∈ W := by
    apply Entries.solve hu W (d.coef x i) (fun a b => h₃ _ _) _ j
    intro a
    change (∑ b, d.coef x i b * d.vert x (u a) (d.f b)) ∈ W
    rw [d.vertical]
    exact d.entry x W hs (h (.inr (.inr (i,a))))
  have hp : ∀ i, CrossBlock.pack (d.vert x) (d.horiz x) d.f d.g (d.coef x) (d.dual x)
      ((spare d.f).erase d.p) i ∈ W := by
    rintro ((⟨a,b⟩|⟨a,b⟩)|⟨a,b⟩|⟨a,b⟩)
    · exact h₁ a b
    · exact h₂ a b
    · exact h₃ _ _
    · exact h₄ a b
  obtain ⟨hl,hh⟩ := CrossBlock.recover _ _ _ _ _ _ (fun _ _ => rfl) (d.horizontal x) _ W hp
  have hm : (d.vert x).mulVecLin (d.vector x) = 0 := funext (d.relation x)
  rintro (⟨a,b⟩|⟨a,b⟩)
  · change d.vert x a b + (if a = .inl b then d.slope x b else 0) ∈ W
    refine W.add_mem (unpack_drop _ _ _ (d.vertical x) _ hm d.p
      (by rw [d.vector_one]; exact one_ne_zero) W hv hl a b) ?_
    split
    · exact hs b
    · exact W.zero_mem
  exact hh a b

variable [Fintype Z]

theorem kept_size (hg : d.k ≤ d.t + Fintype.card Z) :
    Fintype.card (d.Kept Z) + (Fintype.card S + (price d.k d.t (Fintype.card Z) - d.k)) =
    Fintype.card (Keys S Z) := by
  have hm := spare_count d.hf
  have hn := spare_count d.hg
  have hp : 1 ≤ d.k := card_pos.mpr ⟨_,d.hp⟩
  have hq := Bilateral.price_ge hp (t := d.t) (z := Fintype.card Z)
  have hc := CrossBlock.count (Nat.add_comm _ _ |>.trans hm) (Nat.add_comm _ _ |>.trans hn) hg
  have he : Fintype.card d.Marks + 1 = d.k := by
    rw [Fintype.card_coe,card_erase_of_mem d.hp]
    unfold k at *
    omega
  simp only [Kept,Keys,Fintype.card_sum,Fintype.card_prod,Fintype.card_coe]
  rw [show #(spare d.f) = Fintype.card d.Marks + 1 from he.symm,
    add_mul _ 1 _,one_mul,Fintype.card_coe] at hc
  rw [Fintype.card_coe] at he
  unfold k t at *
  rw [← he] at hm hq ⊢
  omega

end Index
end Gross.Spectrum
