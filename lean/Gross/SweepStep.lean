import Gross.OnePivot

/-! Size and support invariants for the recursion. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

/-- k pivots, b+1 final excess rows, f diagonal positions left untouched. -/
def demand (b k f : ℕ) := need b k + 2^k*f

lemma recurrence (b k f : ℕ) :
    demand b (k+1) f + k = 2*demand b k f + b + 1 := by
  unfold demand
  have h := need_next b k
  rw [pow_succ]
  nlinarith

lemma enough (b k f : ℕ) : k ≤ demand b k f :=
  le_trans (Nat.le_add_left _ _) (Nat.le_add_right (need b k) _)

omit [Fintype I] in
lemma partition_step {b k f : ℕ} (hv : D ⊆ V) (hu : D ⊆ U)
    (hd : demand b (k+1) f ≤ #D) (he : #V + (k+1) = #U + b + 1) :
    ∃ Q B, Q ⊆ D ∧ B ⊆ D ∧ B.Nonempty ∧ Disjoint B Q ∧
      #Q = demand b k f ∧ #(U \ Q) = #(V \ B) + 1 := by
  have h := recurrence b k f
  have hl := enough b k f
  obtain ⟨J,hj,hm⟩ := exists_subset_card_eq hd
  obtain ⟨Q,hq,hn⟩ := exists_subset_card_eq
    (show demand b k f ≤ #J by omega)
  refine ⟨Q,J \ Q,hq.trans hj,sdiff_subset.trans hj,?_,?_,hn,?_⟩
  · rw [← card_pos,card_sdiff_of_subset hq]
    omega
  · exact Finset.disjoint_left.mpr (fun _ ht => (mem_sdiff.mp ht).2)
  · have hv' : J \ Q ⊆ V := sdiff_subset.trans (hj.trans hv)
    have hc := card_le_card (hj.trans hu)
    have hs := card_le_card (hj.trans hv)
    rw [card_sdiff_of_subset (hq.trans (hj.trans hu)),card_sdiff_of_subset hv',
      card_sdiff_of_subset hq]
    omega

def Hits (M : Matrix I I K) (A V U Q : Finset I) : Prop :=
  (∀ i ∈ U, i ∉ Q → ∃ v, OnSet U v ∧ Zeros M V v ∧ v i ≠ 0) ∧
    (∀ i ∈ A, i ∉ V → ∃ v, OnSet U v ∧ Zeros M V v ∧ (M *ᵥ v) i ≠ 0)

def Stable (M : Matrix I I K) (A V U P Q : Finset I) (k : ℕ) : Prop :=
  ∀ L, Delta Q M L → Compress L V U (U \ P) ∧ (0 < k → Hits L A V U Q)

omit [Fintype I] in
lemma erase_diff (C P : Finset I) (p : I) : C \ insert p P = (C.erase p) \ P := by
  ext i
  simp only [mem_sdiff,mem_insert,mem_erase]
  tauto

lemma stable_step {R : Finset I} {k : ℕ} (hw : OnSet (U \ R) v)
    (hp : v p = 1) (hz : Zeros M V v) (hv : ∀ i ∈ U \ R, v i ≠ 0)
    (ho : ∀ i ∈ A, i ∉ V → (M *ᵥ v) i ≠ 0)
    (h : Delta R M N) (hq : Q ⊆ R) (hpr : p ∉ R)
    (hs : Stable N A V (U.erase p) P Q k)
    (hk : k = 0 → Q = R) : Stable N A V U (insert p P) Q (k+1) := by
  intro L hl
  have he : L *ᵥ v = M *ᵥ v := (h.trans hl (Subset.refl R) hq).mul
    (fun i hi => hw i fun ht => (mem_sdiff.mp ht).2 hi)
  have hz' : Zeros L V v := fun i hi => by rw [he,hz i hi]
  have hu := hw.mono (sdiff_subset (s := U) (t := R))
  obtain ⟨hc,hd⟩ := hs L hl
  rw [erase_diff]
  refine ⟨fun y hy hy' => single hu hp hz' y hy (hc y hy hy'),fun _ => ⟨?_,?_⟩⟩
  · intro i hi hiq
    by_cases hir : i ∈ R
    · have ht : 0 < k := Nat.pos_of_ne_zero (fun e => hiq ((hk e).symm ▸ hir))
      have hep : i ≠ p := fun e => hpr (e ▸ hir)
      obtain ⟨y,hy,hzy,hn⟩ := (hd ht).1 i (mem_erase.mpr ⟨hep,hi⟩) hiq
      exact ⟨y,hy.mono (erase_subset _ _),hzy,hn⟩
    exact ⟨v,hu,hz',hv i (mem_sdiff.mpr ⟨hi,hir⟩)⟩
  · intro i hi hi'
    exact ⟨v,hu,hz',by rw [he]; exact ho _ hi hi'⟩

end Gross.Sweep
