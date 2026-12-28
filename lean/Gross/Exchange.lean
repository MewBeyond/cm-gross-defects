import Gross.FreeRank

/-! Replace one pivot column by a normalized solution and its unused row values. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

def adjust (M : Matrix I I K) (B : Finset I) (v : I → K) : Matrix I I K :=
  M - diagonal (fun i => if i ∈ B then (M *ᵥ v) i / v i else 0)

lemma adjusts (M : Matrix I I K) (B : Finset I) (v : I → K) :
    Delta B M (adjust M B v) := by
  intro i j h
  simp only [adjust,Matrix.sub_apply,diagonal_apply]
  by_cases he : i = j
  · rw [if_pos he,if_neg (h.resolve_left (not_not.mpr he)),sub_zero]
  rw [if_neg he,sub_zero]

lemma adjusted (M : Matrix I I K) (B : Finset I) (v : I → K) (i : I) :
    (adjust M B v *ᵥ v) i =
      (M *ᵥ v) i - (if i ∈ B then (M *ᵥ v) i / v i else 0) * v i := by
  rw [adjust,Matrix.sub_mulVec,Pi.sub_apply,mulVec_diagonal]

def record (M : Matrix I I K) (B A C W T : Finset I) (p : I) (v : I → K) :
    (↥A × ↥(C.erase p)) ⊕ ↥(W.erase p) ⊕ ↥(A \ T) → K :=
  Sum.elim (fun ij => adjust M B v ij.1.val ij.2.val)
    (Sum.elim (fun j => v j) (fun i => (M *ᵥ v) i))

lemma recover (h : OnSet W v) (hp : v p = 1) (hz : Zeros M T v)
    (hw : W ⊆ C) (E : Subfield K)
    (he : ∀ a, record M B A C W T p v a ∈ E) (i : I) (hi : i ∈ A)
    (j : I) (hj : j ∈ C) : M i j ∈ E := by
  have hv (r : I) : v r ∈ E := by
    by_cases hr : r = p
    · rw [hr,hp]
      exact E.one_mem
    by_cases hu : r ∈ W
    · exact he (.inr (.inl ⟨r,mem_erase.mpr ⟨hr,hu⟩⟩))
    rw [h r hu]
    exact E.zero_mem
  have hm : (M *ᵥ v) i ∈ E := by
    by_cases ht : i ∈ T
    · rw [hz i ht]
      exact E.zero_mem
    exact he (.inr (.inr ⟨i,mem_sdiff.mpr ⟨hi,ht⟩⟩))
  have ho (r : I) (hr : r ∈ C) (hn : r ≠ p) : M i r ∈ E := by
    have he' : adjust M B v i r ∈ E := he (.inl (⟨i,hi⟩,⟨r,mem_erase.mpr ⟨hn,hr⟩⟩))
    by_cases h' : i = r ∧ i ∈ B
    · rw [adjust,Matrix.sub_apply,diagonal_apply,if_pos h'.1,if_pos h'.2] at he'
      simpa using E.add_mem he' (E.div_mem hm (hv i))
    rwa [adjusts M B v i r (not_and_or.mp h')] at he'
  by_cases hjp : j = p
  · subst j
    change (∑ a, M i a * v a) ∈ E at hm
    rw [← sum_erase_add _ _ (mem_univ p),hp,mul_one] at hm
    have hs : (∑ a ∈ univ.erase p, M i a * v a) ∈ E := by
      refine E.sum_mem (fun a ha => ?_)
      by_cases hu : a ∈ C
      · exact E.mul_mem (ho a hu (mem_erase.mp ha).1) (hv a)
      rw [(h.mono hw) a hu,mul_zero]
      exact E.zero_mem
    simpa using E.sub_mem hm hs
  exact ho j hj hjp

theorem Free.exchange (hg : Free F M A C) (B : Finset I) (ht : T ⊆ A) (hw : W ⊆ C)
    (hc : #W = #T + 1) (hwp : p ∈ W) (h : OnSet W v)
    (hp : v p = 1) (hz : Zeros M T v) :
    AlgebraicIndependent F (record M B A C W T p v) := by
  apply Costs.independent
  intro H _ g he
  have hg' := independent_cost hg H g (fun ij =>
    recover h hp hz hw (known F (Set.range g)) he ij.1.val ij.1.2 ij.2.val ij.2.2)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe] at hg' ⊢
  rw [card_erase_of_mem (hw hwp),card_erase_of_mem hwp,card_sdiff_of_subset ht]
  have ha := card_le_card ht
  have hl := card_le_card hw
  have e : #A * #C = #A * (#C-1) + #A := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel (by omega)]
  omega

end Gross.Sweep
