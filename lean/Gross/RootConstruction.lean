import Gross.RootSplit

/-! Building a finite tower with the requested degree bounds from a schedule. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Equiv Fintype Permutation
variable [IsAlgClosed K] {α : Type} [Fintype α] [DecidableEq α]
    {E D B : IntermediateField ℚ K} {v : α → K}

/-- The polynomial step selects the sum. Its entire block can then be
read off using only radicals. Previously output labels remain available. -/
theorem take_block (ha : ∀ i, IsAlgebraic E (v i))
    (hi : Function.Injective v) (hg : alternatingGroup α ≤ groupOf v E)
    (hst : Stable E v) (hc : 8 ≤ card α) (hD : E ≤ D)
    (s c : Finset α) (hB : D ≤ B) (hsB : ∀ i ∈ s, v i ∈ B)
    (hU : s.card = 3 → HasUnity D) (hsc : Disjoint s c) (hs : s.card ≤ 3) (hk : ∀ i ∈ c, v i ∈ D) :
    ∃ F d ds, PureTower D (d::ds) F ∧ F ≤ B ∧ d ≤ (card α-c.card).choose s.card ∧
      (∀ a ∈ ds, a = 0) ∧ ∀ i ∈ s ∪ c, v i ∈ F := by
  let x := ∑ i ∈ s, v i
  let p := minpoly D x
  have ha' := raise_roots ha hD
  have hp : p ≠ 0 := minpoly.ne_zero (sum_alg ha' s).isIntegral
  have scale := hst.extend hD
  have hd := degree_sum ha' hi scale s c hsc hk
  have e := step_extend D x
  have hsym := symmetric_step hc hi hg scale hs
  have hstep := extend_le hB (B.sum_mem hsB)
  obtain ⟨F,ds,t,hl,hFB,hz,hv⟩ := split_block hstep
    (raise_roots ha' e.le) hs hsym e.mem (fun e' => (hU e').up e.le) hsB
  refine ⟨F,p.natDegree,ds,.more (.poly p hp (minpoly.aeval D x)) t,hFB,hd,hz,?_⟩
  intro i he
  rcases Finset.mem_union.mp he with u|u
  · exact hv _ u
  exact hl (e.le (hk _ u))

theorem build_schedule (ha : ∀ i, IsAlgebraic E (v i))
    (hi : Function.Injective v) (hg : alternatingGroup α ≤ groupOf v E)
    (hst : Stable E v) (hc : 8 ≤ card α)
    {n m : ℕ} {budget : List ℕ} (plan : Schedule n m budget) (hm : m ≤ 3)
    (hU : m = 3 → HasUnity D) (hB : D ≤ B) (hD : E ≤ D) (s c : Finset α) (hn : n+c.card = card α) (hs : s.card = m)
    (hsB : ∀ i ∈ s, v i ∈ B) (hsc : Disjoint s c) (hk : ∀ i ∈ c, v i ∈ D) :
    ∃ F ds, PureTower D ds F ∧ F ≤ B ∧ Within ds budget ∧ ∀ i ∈ s, v i ∈ F := by
  induction plan generalizing D s c with
  | zero n ds =>
    have pay : Within [] ds := by
      clear hn hs hsc hk hsB s c
      induction ds with
      | nil => exact .nil
      | cons _ _ ih => exact .skip ih
    rw [Finset.card_eq_zero.mp hs]
    exact ⟨D,[],.empty D,hB,pay,by simp⟩
  | skip _ ih =>
    obtain ⟨F,ds,t,hFB,b,hv⟩ := ih hm hU hB hD s c hn hs hsB hsc hk
    exact ⟨F,ds,t,hFB,.skip b,hv⟩
  | @take n m b d ds hb hb' hd _ ih =>
    obtain ⟨r,hr,er⟩ := Finset.exists_subset_card_eq (show b ≤ s.card by omega)
    have hrc := Finset.disjoint_of_subset_left hr hsc
    obtain ⟨G,a,free,t,hGB,he,hf,hg'⟩ := take_block ha hi hg hst hc hD r c
      hB (fun _ hui => hsB _ (hr hui)) (fun _ => hU (by omega)) hrc (by omega) hk
    have hnew : n-b + (r ∪ c).card = card α := by
      rw [Finset.card_union_of_disjoint hrc]
      have hle := (Finset.card_union_of_disjoint hrc).symm.le.trans (Finset.card_le_univ _)
      omega
    have he' : a ≤ d := by
      rw [er,show card α - c.card = n by omega] at he
      exact he.trans hd
    have hs' : (s \ r).card = m-b := by rw [Finset.card_sdiff_of_subset hr,hs,er]
    obtain ⟨F,out,u,hFB,pay,hv⟩ := ih (by omega) (fun _ => by omega) hGB
      (hD.trans t.subset) (s \ r) (r ∪ c) hnew hs' (fun _ hu => hsB _ (Finset.sdiff_subset hu))
      (Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint,
        Finset.disjoint_of_subset_left Finset.sdiff_subset hsc⟩) hg'
    refine ⟨F,_,t.append u,hFB,.pay he' (free_prefix hf pay),?_⟩
    intro i him
    by_cases hir : i ∈ r
    · exact u.subset (hg' i (Finset.mem_union_left _ hir))
    exact hv i (Finset.mem_sdiff.mpr ⟨him,hir⟩)

end Gross.LogTower
