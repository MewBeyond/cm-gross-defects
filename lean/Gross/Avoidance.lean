import Gross.Budget
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.AlgebraicCard
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-! Choosing finitely many extra independent values in arbitrary open neighborhoods. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Set Filter
open scoped Topology

variable {Y J K F : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [Field F] [Algebra F K] [Countable F]

lemma dense_extra (F : Type) [Field F] [Algebra F K] [Countable F]
    [Fintype Y] (x : Y → K) :
    Dense {y : K | Transcendental (Algebra.adjoin F (range x)) y} := by
  let R := Algebra.adjoin F (range x)
  letI : Countable R := by
    change Countable ↥(Algebra.adjoin F (range x))
    rw [Algebra.adjoin_range_eq_range_aeval]
    letI : Countable (MvPolynomial Y F) := by
      change Countable ((Y →₀ ℕ) →₀ F)
      infer_instance
    exact (Set.countable_range (MvPolynomial.aeval (R := F) x)).to_subtype
  let S := {y : K | IsAlgebraic R y}
  letI : Countable S := (Algebraic.countable R K).to_subtype
  have hd : Dense (⋂ i : S, (Set.univ \ {i.val})) :=
    dense_iInter_of_isOpen (fun i => isOpen_univ.sdiff isClosed_singleton)
      (fun i => dense_univ.diff_finite (Set.finite_singleton i.val))
  exact hd.mono fun y hy hm => (Set.mem_iInter.mp hy ⟨y,hm⟩).2 rfl

theorem extend_near [Fintype Y] {x : Y → K} (hx : AlgebraicIndependent F x)
    (J : Type) [Fintype J] (U : J → Set K)
    (hU : ∀ j, IsOpen (U j)) (hn : ∀ j, (U j).Nonempty) :
    ∃ y : J → K, (∀ j, y j ∈ U j) ∧ AlgebraicIndependent F (Sum.elim x y) := by
  revert U
  refine Fintype.induction_empty_option (P := fun J => ∀ (U : J → Set K),
    (∀ j, IsOpen (U j)) → (∀ j, (U j).Nonempty) →
    ∃ y : J → K, (∀ j, y j ∈ U j) ∧ AlgebraicIndependent F (Sum.elim x y))
    (fun I J _ e ih U hU hn => ?_) ?_ (fun I _ ih U hU hn => ?_) J
  · letI := Fintype.ofEquiv _ e.symm
    obtain ⟨y,hy,ha⟩ := ih (U ∘ e) (fun i => hU _) (fun i => hn _)
    refine ⟨y ∘ e.symm,fun i => by simpa using hy (e.symm i),?_⟩
    have h := ha.comp _ (Equiv.sumCongr (Equiv.refl Y) e.symm).injective
    convert h using 1
    funext i
    cases i <;> rfl
  · intro U _ _
    let q : Y ⊕ PEmpty → Y := Sum.elim id PEmpty.elim
    have hi : Function.Injective q := by
      rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (show i = j from h)
      · cases j
      · cases i
      · cases i
    refine ⟨PEmpty.elim,fun i => i.elim,?_⟩
    have he : Sum.elim x (PEmpty.elim : PEmpty → K) = x ∘ q := by
      funext i
      rcases i with i|i
      · rfl
      · cases i
    rw [he]
    exact hx.comp q hi
  · obtain ⟨y,hy,ha⟩ := ih (U ∘ some) (fun i => hU _) (fun i => hn _)
    obtain ⟨z,hz,hu⟩ := (dense_extra F (Sum.elim x y)).exists_mem_open (hU none) (hn none)
    let v : Option I → K := fun i => Option.elim i z y
    let q : Y ⊕ Option I → Unit ⊕ Y ⊕ I :=
      Sum.elim (fun i => .inr (.inl i)) (fun i => Option.elim i (.inl ()) (fun j => .inr (.inr j)))
    have hi : Function.Injective q := by
      rintro (i|_|i) (j|_|j) h <;> simp_all only [q,Sum.elim_inl,Sum.elim_inr,
        Option.elim_none,Option.elim_some,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq]
    have hh : AlgebraicIndependent F (Sum.elim (fun _ : Unit => z) (Sum.elim x y)) :=
      ha.sumElim (algebraicIndependent_unique_type_iff.mpr hz)
    refine ⟨v,?_,?_⟩
    · rintro (_|i)
      · exact hu
      · exact hy i
    have he : Sum.elim x v = Sum.elim (fun _ : Unit => z) (Sum.elim x y) ∘ q := by
      funext i
      rcases i with i|_|i <;> rfl
    rw [he]
    exact hh.comp q hi

end Gross.Spectrum
