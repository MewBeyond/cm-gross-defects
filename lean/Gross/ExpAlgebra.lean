import Gross.Simultaneous
import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
import Mathlib.Combinatorics.Matroid.Circuit

/-! A finite
presentation over an infinitely generated field can be reduced to an
independent subset of the original generators together with the parameters. -/

noncomputable section
namespace Gross.Exponential

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open AlgebraicIndependent

variable {K F S : Type} [Field F] [Field K] [Algebra F K] {Y : Set K} {x : K}

lemma include_alg (h : IsAlgebraic F x) : x ∈ known F Y :=
  IntermediateField.isAlgebraic_adjoin_iff.mp (h.tower_top (IntermediateField.adjoin F Y))

lemma of_zpow {c : ℤ} (hc : c ≠ 0) (h : x^c ∈ known F Y) : x ∈ known F Y := by
  cases c with
  | ofNat n =>
    rw [Int.ofNat_eq_coe,zpow_natCast] at h
    exact IsAlgebraic.of_pow (Nat.pos_of_ne_zero (fun e : n = 0 => hc (by rw [e]; rfl))) h
  | negSucc n =>
    have hi := (known F Y).inv_mem h
    rw [zpow_negSucc,inv_inv] at hi
    exact IsAlgebraic.of_pow (Nat.succ_pos n) hi

lemma join_known (A Y : Set K) :
    known (IntermediateField.adjoin F A) Y = known F (A ∪ Y) := by
  ext v
  change IsAlgebraic (Algebra.adjoin (IntermediateField.adjoin F A) Y) v ↔
    IsAlgebraic (Algebra.adjoin F (A ∪ Y)) v
  rw [← IntermediateField.isAlgebraic_adjoin_iff,← IntermediateField.isAlgebraic_adjoin_iff,
    ← IntermediateField.adjoin_adjoin_left]
  rfl

theorem finite_support [Fintype S] {A : Set K} {f : S → K}
    (hf : ∀ i, f i ∈ known (IntermediateField.adjoin F A) Y) :
    ∃ U ⊆ A ∪ Y, U.Finite ∧ (matroid F K).Indep U ∧ ∀ i, f i ∈ known F U := by
  have he : Set.range f ⊆ (matroid F K).closure (A ∪ Y) := by
    rw [← known_eq,← join_known]
    exact Set.range_subset_iff.mpr hf
  obtain ⟨U,hu,hfin,hi,hg⟩ :=
    Matroid.exists_subset_finite_closure_of_subset_closure (Set.finite_range f) he
  rw [← known_eq] at hg
  exact ⟨U,hu,hfin,hi,Set.range_subset_iff.mp hg⟩

end Gross.Exponential
