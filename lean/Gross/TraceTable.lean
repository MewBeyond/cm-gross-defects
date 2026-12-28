import Gross.Embeddings
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.Norm.Transitivity

/-! Trace and norm via the eight displayed embeddings. The target of
each local embedding need not itself be algebraically closed. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue Function
open scoped Classical
set_option autoImplicit false

scoped instance finiteK : FiniteDimensional ℚ FieldK :=
  .of_finrank_pos (by rw [degree_eight]; decide)

variable {p : ℕ} [Fact p.Prime] {d : Table}
  (h : CheckedRoots p d) (s : Separate p d)

abbrev CLocal (p : ℕ) [Fact p.Prime] := AlgebraicClosure ℚ_[p]

def extendLocal (p : ℕ) [Fact p.Prime] : ℚ_[p] →ₐ[ℚ] CLocal p :=
  (algebraMap ℚ_[p] (CLocal p)).toRatAlgHom

include s in
lemma closure_maps :
    Bijective (fun i => (extendLocal p).comp (embedding h i)) := by
  have hi : Injective (fun i => (extendLocal p).comp (embedding h i)) := by
    intro i j e
    apply (all_maps h s).injective
    apply AlgHom.ext
    intro x
    exact (extendLocal p).injective (DFunLike.congr_fun e x)
  apply hi.bijective_of_nat_card_le
  apply (card_algHom_le_finrank ℚ FieldK (CLocal p)).trans
  rw [degree_eight,Nat.card_eq_fintype_card]
  decide

include s in
theorem trace_table (x : FieldK) :
    algebraMap ℚ ℚ_[p] (Algebra.trace ℚ FieldK x) = ∑ i, embedding h i x := by
  let e := Equiv.ofBijective _ (closure_maps h s)
  apply (show Function.Injective (extendLocal p) from (extendLocal p).injective)
  rw [AlgHom.commutes,trace_eq_sum_embeddings,map_sum]
  exact (Fintype.sum_equiv e (fun i => extendLocal p (embedding h i x)) (fun σ => σ x)
    (fun _ => rfl)).symm

include s in
theorem norm_table (x : FieldK) :
    algebraMap ℚ ℚ_[p] (Algebra.norm ℚ x) = ∏ i, embedding h i x := by
  let e := Equiv.ofBijective _ (closure_maps h s)
  apply (show Function.Injective (extendLocal p) from (extendLocal p).injective)
  rw [AlgHom.commutes,Algebra.norm_eq_prod_embeddings,map_prod]
  exact (Fintype.prod_equiv e (fun i => extendLocal p (embedding h i x)) (fun σ => σ x)
    (fun _ => rfl)).symm

end Gross.OcticField
