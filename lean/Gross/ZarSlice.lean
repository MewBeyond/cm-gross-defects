import Gross.ThinSlice
import Mathlib.Algebra.Polynomial.Roots

/-! Polynomial constructibility on an affine parameter. -/

noncomputable section
namespace Gross.Slice

open Polynomial
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K : Type} [Field K]

inductive Test (K : Type) [Field K] : Set K → Prop
  | zero (f : K[X]) : Test K {t | eval t f = 0}
  | compl {S} : Test K S → Test K Sᶜ
  | union {S T} : Test K S → Test K T → Test K (S ∪ T)

theorem finite_side {S : Set K} (h : Test K S) : S.Finite ∨ Sᶜ.Finite := by
  classical
  induction h with
  | zero f =>
    by_cases h : f = 0
    · right
      simp [h]
    left
    refine f.roots.toFinset.finite_toSet.subset ?_
    intro x hx
    rw [Finset.mem_coe,Multiset.mem_toFinset,Polynomial.mem_roots h]
    exact hx
  | compl _ ih =>
    rw [compl_compl]
    exact ih.symm
  | union _ _ ih ik =>
    rw [Set.compl_union]
    rcases ih with hi | hi
    · exact ik.elim (fun h => Or.inl (hi.union h))
        (fun h => Or.inr (h.subset Set.inter_subset_right))
    exact Or.inr (hi.subset Set.inter_subset_left)

theorem obstruction {S : Set K} {u v : ℕ → K} (hu : Function.Injective u)
    (hv : Function.Injective v) (h1 : ∀ n, u n ∈ S) (h2 : ∀ n, v n ∉ S) :
    ¬ Test K S := by
  intro h
  rcases finite_side h with h | h
  · exact (Set.infinite_range_of_injective hu) (h.subset (by rintro _ ⟨i,rfl⟩; exact h1 i))
  exact (Set.infinite_range_of_injective hv) (h.subset (by rintro _ ⟨i,rfl⟩; exact h2 i))

/-- Two infinite lists on a line suffice. Their affine coordinates can
be chosen inside two different open residue discs. -/
theorem nonconstructible {F V I : Type} [NontriviallyNormedField F]
    [CompleteSpace F] [ProperSpace F] [NormedAddCommGroup V] [NormedSpace F V]
    [FiniteDimensional F V] [Fintype I]
    (L : I → V →ₗ[F] F × F) (hs : Separates L)
    (x : F → V) (C : F → Submodule F V)
    (hx : ∀ t, x t ≠ 0) (hc : ∀ t, Split L (x t) (C t))
    (u v : ℕ → F) (hu : Function.Injective u) (hv : Function.Injective v)
    (h1 : ∀ n, Plane L (C (u n))) (h2 : ∀ n, ¬ Plane L (C (v n))) :
    ¬ Test F {t | x t ∈ closure {y | y ≠ 0 ∧ 2 ≤ defect L y}} := by
  exact obstruction hu hv (fun n => (test hs (hx _) (hc _)).mpr (h1 n))
    (fun n h => h2 n ((test hs (hx _) (hc _)).mp h))

end Gross.Slice
