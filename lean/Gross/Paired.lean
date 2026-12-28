import Gross.JointPrice
import Gross.Cubic

/-! Interpreting supported basis matrices as rectangular kernels. -/

noncomputable section
namespace Gross.Bilateral

open Matrix Module CrossBlock
open scoped Classical
set_option autoImplicit false

variable {S Z I F K R : Type} [CommRing R] [Field F] [Field K] [Algebra F K]

abbrev Square (S Z R : Type) := Matrix (S ⊕ Z) (S ⊕ Z) R

def diagonal (Z : Type) (d : S → R) : Square S Z R :=
  Matrix.diagonal (Sum.elim d 0)

def rect (M : Square S Z R) := M.submatrix id (Sum.inl : S → S ⊕ Z)

def inside {O : Type} (M : Matrix ((S ⊕ Z) ⊕ O) (S ⊕ Z) R) : Square S Z R :=
  M.submatrix Sum.inl id

def mark [Fintype I] (U : Matrix (S ⊕ Z) I R) : S → R :=
  fun s => ∑ j, U (.inl s) j

lemma independent_pair {O : Type} {M : Matrix ((S ⊕ Z) ⊕ O) (S ⊕ Z) K}
    (h : Generic F M) :
    AlgebraicIndependent F (entries (rect (inside M)) (rect (inside M)ᵀ)) := by
  let f : ((S ⊕ Z) × S) ⊕ (Z × S) → ((S ⊕ Z) ⊕ O) × (S ⊕ Z) :=
    Sum.elim (fun a => (.inl a.1,.inl a.2)) (fun a => (.inl (.inl a.2),.inr a.1))
  have he : entries (rect (inside M)) (rect (inside M)ᵀ) =
      (fun a => M a.1 a.2) ∘ f := by
    funext a
    cases a <;> rfl
  rw [he]
  apply AlgebraicIndependent.comp h f
  rintro (⟨i,j⟩|⟨i,j⟩) (⟨a,b⟩|⟨a,b⟩) e <;> simp_all [f,and_comm]

lemma diagonal_map {W : Type} [CommRing W] (Z : Type) (f : R →+* W) (d : S → R) :
    (diagonal Z d).map f = diagonal Z (f ∘ d) := by
  ext i j
  by_cases hi : i = j
  · subst j
    cases i <;> simp [diagonal]
  · simp [diagonal,hi]

lemma rect_shift (M : Square S Z K) (d : S → K) :
    rect (M - diagonal Z d) = shift (rect M) d := by
  ext i j
  change M i (.inl j) - diagonal Z d i (.inl j) =
    M i (.inl j) - if i = Sum.inl j then d j else 0
  by_cases he : i = .inl j
  · subst i
    simp [diagonal]
  · simp [diagonal,he]

variable [Fintype S] [Fintype Z] [Fintype I]

omit [Fintype I] in
lemma restrict_mul {X : Type} (D : Matrix X (S ⊕ Z) K)
    (U : Matrix (S ⊕ Z) I K) (h : ∀ z j, U (.inr z) j = 0) :
    D.submatrix id Sum.inl * U.submatrix Sum.inl id = D * U := by
  ext i j
  rw [Matrix.mul_apply,Matrix.mul_apply,Fintype.sum_sum_type]
  simp [h]

theorem witnessed (M : Square S Z K) (d : S → K)
    (U : Matrix (S ⊕ Z) I K) (L : Matrix I (S ⊕ Z) K) (hl : L * U = 1)
    (hu : (M - diagonal Z d) * U = 0) (hz : ∀ z j, U (.inr z) j = 0) :
    Fintype.card I ≤ finrank K (solution (rect M) d) ∧
      mark U ∈ solution (rect M) d := by
  let V := U.submatrix (Sum.inl : S → S ⊕ Z) id
  let L' := L.submatrix id (Sum.inl : S → S ⊕ Z)
  have e : L' * V = 1 := (restrict_mul L U hz).trans hl
  have h : shift (rect M) d * V = 0 := by
    rw [← rect_shift]
    exact (restrict_mul _ U hz).trans hu
  have hi : Function.Injective V.mulVecLin := by
    intro x y f
    have g := congrArg L'.mulVecLin f
    change L' *ᵥ (V *ᵥ x) = L' *ᵥ (V *ᵥ y) at g
    rwa [mulVec_mulVec,mulVec_mulVec,e,one_mulVec,one_mulVec] at g
  have hs : LinearMap.range V.mulVecLin ≤ solution (rect M) d := by
    rintro _ ⟨x,rfl⟩
    rw [solution,← shift_eq,LinearMap.mem_ker]
    change shift (rect M) d *ᵥ (V *ᵥ x) = 0
    rw [mulVec_mulVec,h,zero_mulVec]
  have ht := Submodule.finrank_mono hs
  rw [LinearMap.finrank_range_of_inj hi,finrank_pi] at ht
  refine ⟨ht,hs ⟨fun _ => 1,?_⟩⟩
  funext i
  change (∑ j, U (.inl i) j * 1) = _
  simp [mark]

end Gross.Bilateral
