import Gross.Perturbation
import Gross.Functor
import Gross.Bounds

/-! The change of parameters on a rectangular matrix, with a set of
additional independent rows on which the marked vector must not vanish. -/

noncomputable section
namespace Gross
namespace Grid

open Matrix Finset
open scoped Classical
set_option autoImplicit false

variable {I Z A B O R : Type} [CommRing R] [Fintype I] [Fintype Z] [Fintype A] [Fintype B]
variable (o : I)

omit [Fintype I] [Fintype Z] [Fintype A] [Fintype B] in
lemma product_mem {X Y T : Type} [Fintype T]
    (J : Ideal R) {M : Matrix X T R} (h : ∀ i j, M i j ∈ J)
    (N : Matrix T Y R) (i : X) (j : Y) : (M * N) i j ∈ J := by
  rw [Matrix.mul_apply]
  exact J.sum_mem fun t _ => J.mul_mem_right _ (h i t)

lemma quadratic_mem (J : Ideal R) (D : Data I Z A B R)
    (h : ∀ i j, D i j ∈ J) :
    ∀ i j, tail o D i j ∈ J ^ 2 := by
  have hs (s : Col I Z A B) : slopes o D s ∈ J := by
    rcases s with ⟨j,i⟩|(a|b)
    · exact J.sum_mem fun _ _ => product_mem J h (unitRows o) _ _
    · exact J.zero_mem
    · exact J.sum_mem fun _ _ => product_mem J h (unitRows o) _ _
  have ht (i j) : tangent o D i j ∈ J := by
    apply J.sub_mem (h i j)
    change (if i = Sum.inl j then slopes o D j else 0) ∈ J
    split
    · exact hs j
    · exact J.zero_mem
  have hc (s i) : correction o D s i ∈ J := by
    apply J.neg_mem
    rcases s with ⟨j,t⟩|e
    · change insertRow o (fun r => (tangent o D * (unitRows o : BasisRows I Z A B R)) r i) (.inl (j,t)) ∈ J
      rw [insertRow]
      split
      · cases j
        · exact J.zero_mem
        · exact product_mem J ht (unitRows o) _ _
      · exact product_mem J ht (unitRows o) _ _
    · exact product_mem J ht (unitRows o) _ _
  have hm (i j) : (tangent o D * correction o D) i j ∈ J ^ 2 := by
    rw [sq,Matrix.mul_apply]
    exact (J * J).sum_mem fun s _ => Ideal.mul_mem_mul (ht i s) (hc s j)
  intro i j
  exact (J ^ 2).neg_mem (product_mem _ hm select i j)

open MvPolynomial

abbrev Index (I Z A B O : Type) := (Row I Z A B ⊕ O) × Col I Z A B
abbrev Poly (I Z A B O F : Type) [Field F] := MvPolynomial (Index I Z A B O) F

section Model

def entries (O F : Type) [Field F] : Data I Z A B (Poly I Z A B O F) :=
  Matrix.of fun i j => X (.inl i,j)

def changeTuple (O F : Type) [Field F] :
    Index I Z A B O → Poly I Z A B O F
  | (.inl i,j) => transform o (entries O F) i j
  | (.inr e,j) => X (.inr e,j)

theorem independent (O F : Type) [Field F] :
    AlgebraicIndependent F (changeTuple (Z := Z) (A := A) (B := B) o O F) := by
  let c : Index I Z A B O → F := fun p => Sum.elim (fun i => base o i p.2) (fun _ => 0) p.1
  let q : Index I Z A B O → Poly I Z A B O F :=
    fun p => Sum.elim (fun i => tail o (entries O F) i p.2) (fun _ => 0) p.1
  have hh (i) : q i ∈ Change.origin _ F ^ 2 := by
    rcases i with ⟨r|e,j⟩
    · exact quadratic_mem o _ (entries O F) (fun i j => Change.var _) r j
    · exact (Change.origin _ _ ^ 2).zero_mem
  have he : changeTuple o O F = fun i => C (c i) + X i + q i := by
    funext i
    rcases i with ⟨r|e,j⟩
    · simp [c,q,changeTuple,transform,map_base,entries]
    · simp [c,q,changeTuple]
  rw [he]
  exact Change.independent c q hh

variable (O F : Type) [Field F]

def testValues (j : Col I Z A B) : Index I Z A B O → F
  | (.inl _,_) => 0
  | (.inr _,s) => if s = j then 1 else 0

lemma test_marked (j s : Col I Z A B) :
    eval (testValues O F j) (marked o (entries O F) s) = 1 := by
  rw [marked_map]
  have he : (entries O F : Data I Z A B _).map (eval (testValues O F j)) = 0 := by
    ext
    simp [entries,testValues]
  rw [he,marked_zero]

lemma nonzero_marked (s : Col I Z A B) : marked o (entries O F) s ≠ 0 := by
  intro h
  have he := test_marked o O F s s
  rw [h,map_zero] at he
  exact zero_ne_one he

lemma nonzero_extra (e : O) :
    (∑ s : Col I Z A B, (X (.inr e,s) : Poly I Z A B O F) * marked o (entries O F) s) ≠ 0 := by
  intro h
  have he := congrArg (eval (testValues O F (pivot o : Col I Z A B))) h
  simp only [map_sum,map_mul,eval_X,test_marked,map_zero,mul_one] at he
  simp [testValues] at he

end Model

variable {F K : Type} [Field F] [Field K] [Algebra F K] [IsAlgClosed K] [Fintype O]

/-- Put the first rows into the polynomial chart. No condition is imposed
on the extra rows except that they remain nonzero on the marked vector. -/
theorem lift (M : Matrix (Row I Z A B ⊕ O) (Col I Z A B) K) (h : Generic F M) :
    ∃ D : Data I Z A B K, (∀ i j, transform o D i j = M (.inl i) j) ∧
      (∀ s, marked o D s ≠ 0) ∧ ∀ e : O, (∑ s, M (.inr e) s * marked o D s) ≠ 0 := by
  obtain ⟨g,hg,he⟩ := Change.specialize _ _ (independent (Z := Z) (A := A) (B := B) o O F) h
  let D : Data I Z A B (Poly I Z A B O F) := entries O F
  refine ⟨D.map g,?_,?_,?_⟩
  · intro i j
    rw [← transform_map]
    exact he (.inl i,j)
  · intro s
    rw [← marked_map]
    exact fun e => nonzero_marked o O F s (hg (e.trans (map_zero g).symm))
  · intro e hz
    apply nonzero_extra (Z := Z) (A := A) (B := B) o O F e
    apply hg
    rw [map_sum,map_zero,← hz]
    exact Finset.sum_congr rfl fun s _ => by
      rw [map_mul,marked_map]
      exact congrArg (· * marked o (D.map g) s) (he (.inr e,s))

end Grid
end Gross
