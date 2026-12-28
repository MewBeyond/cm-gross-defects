import Gross.Cost
import Gross.Support

/-! Unknown regulator columns in an arbitrary adapted basis. If x is
algebraic over the supplied field and its exact fibre contains another
direction, then every vector in the fibre is killed by the projection
onto those columns. The proof eliminates entries using the support of
a second vector, which may be strictly smaller than the support of x. -/

noncomputable section
namespace Gross.Supply

open Module Submodule Matrix Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K F I J : Type} [Field K] [Field F] [Algebra F K] [Fintype I] [Fintype J]
    {A : Matrix I I K} {Q : Matrix J I K} {D : Matrix I J K} {x y : I → K}

/-- The first part of row i when the contribution of column j is removed. -/
def remRow (A : Matrix I I K) (Q : Matrix J I K) (D : Matrix I J K)
    (j : J) (v : I → K) (i : I) : K :=
  (A *ᵥ v) i + ∑ a ∈ univ.erase j, D i a * (Q *ᵥ v) a

lemma split_row (A : Matrix I I K) (Q : Matrix J I K) (D : Matrix I J K)
    (j : J) (v : I → K) (i : I) :
    ((A + D * Q) *ᵥ v) i = remRow A Q D j v i + D i j * (Q *ᵥ v) j := by
  rw [add_mulVec,← mulVec_mulVec,Pi.add_apply,remRow,add_assoc]
  change (A *ᵥ v) i + ∑ a, D i a * (Q *ᵥ v) a = _
  rw [sum_erase_add _ _ (mem_univ j)]

omit [Fintype J] in
lemma eval_mem {E : Subfield K} {v : I → K} (hv : ∀ i, v i ∈ E)
    (hQ : ∀ j i, Q j i ∈ E) (j : J) : (Q *ᵥ v) j ∈ E := by
  exact E.sum_mem fun i _ => E.mul_mem (hQ j i) (hv i)

lemma rem_mem {E : Subfield K} {v : I → K} (hv : ∀ i, v i ∈ E)
    (hA : ∀ i r, A i r ∈ E) (hQ : ∀ j i, Q j i ∈ E) {j : J} {i : I}
    (hD : ∀ a, a ≠ j → D i a ∈ E) : remRow A Q D j v i ∈ E := by
  exact E.add_mem (eval_mem hv hA i) (E.sum_mem fun a ha =>
    E.mul_mem (hD a (mem_erase.mp ha).1) (eval_mem hv hQ a))

/-- Recover one entry in a row from a single local equation. -/
theorem solve_entry {i : I} {j : J} {E : Subfield K}
    (hA : ∀ i r, A i r ∈ E) (hQ : ∀ j i, Q j i ∈ E)
    (hx : ∀ r, x r ∈ E) (hy : ∀ r, y r ∈ E) (hD : ∀ a, a ≠ j → D i a ∈ E)
    (hf : y ∈ fiber (localPair (A + D * Q).mulVecLin) x)
    (hn : x i * (Q *ᵥ y) j - y i * (Q *ᵥ x) j ≠ 0) : D i j ∈ E := by
  have e : x i * ((A + D * Q) *ᵥ y) i =
      ((A + D * Q) *ᵥ x) i * y i := cross (hf i)
  rw [split_row A Q D j y i,split_row A Q D j x i] at e
  have he : D i j =
      (remRow A Q D j x i * y i - x i * remRow A Q D j y i) /
      (x i * (Q *ᵥ y) j - y i * (Q *ᵥ x) j) := by
    rw [eq_div_iff hn]
    linear_combination e
  rw [he]
  exact E.div_mem
    (E.sub_mem (E.mul_mem (rem_mem hx hA hQ hD) (hy i))
      (E.mul_mem (hx i) (rem_mem hy hA hQ hD)))
    (E.sub_mem (E.mul_mem (hx i) (eval_mem hy hQ j))
      (E.mul_mem (hy i) (eval_mem hx hQ j)))

/-- On the support of the normalized witness, replace entry (i,j)
by y i. The normalizing entry itself can be omitted. -/
lemma save_one {j : J} {p : I} (hp : y p = 1)
    (hA : ∀ i r, A i r ∈ known F ∅) (hQ : ∀ b i, Q b i ∈ known F ∅)
    (hx : ∀ r, x r ∈ known F ∅)
    (hg : AlgebraicIndependent F (fun a : I × J => D a.1 a.2))
    (hf : y ∈ fiber (localPair (A + D * Q).mulVecLin) x)
    (hn : ∀ i, y i ≠ 0 → x i * (Q *ᵥ y) j - y i * (Q *ᵥ x) j ≠ 0) : False := by
  let U := univ.erase (p,j)
  let g : ↥U → K := fun v =>
    if v.val.2 = j ∧ y v.val.1 ≠ 0 then y v.val.1 else D v.val.1 v.val.2
  let E := known F (Set.range g)
  have incl : known F (∅ : Set K) ≤ E := known_mono (Set.empty_subset _)
  have data (i : I) (b : J) (ht : (i,b) ≠ (p,j)) :
      (if b = j ∧ y i ≠ 0 then y i else D i b) ∈ E :=
    known_mem F ⟨⟨(i,b),mem_erase.mpr ⟨ht,mem_univ _⟩⟩,rfl⟩
  have hy (i) : y i ∈ E := by
    by_cases he : i = p
    · rw [he,hp]
      exact E.one_mem
    by_cases hz : y i = 0
    · rw [hz]
      exact E.zero_mem
    simpa [hz] using
      data i j (fun ht => he (congrArg Prod.fst ht))
  have other (i b) (hb : b ≠ j) : D i b ∈ E := by
    simpa only [hb,false_and,if_false] using
      data i b (fun ht => hb (congrArg Prod.snd ht))
  have allData (v : I × J) : D v.1 v.2 ∈ E := by
    obtain ⟨i,b⟩ := v
    change D i b ∈ E
    by_cases e : b = j
    · subst b
      by_cases h : y i = 0
      · have he : i ≠ p := fun hip => one_ne_zero (hp.symm.trans (hip ▸ h))
        simpa [h] using data i j (fun ht => he (congrArg Prod.fst ht))
      exact solve_entry (fun l m => incl (hA l m)) (fun l m => incl (hQ l m))
        (fun l => incl (hx l)) hy (other i) hf (hn i h)
    exact other i b e
  have hc := independent_cost hg _ g allData
  rw [Fintype.card_coe] at hc
  have hlt : U.card < Fintype.card (I × J) := by
    rw [← card_univ]
    exact card_erase_lt_of_mem (mem_univ (p,j))
  exact (not_le.mpr hlt) hc

end Gross.Supply
