import Gross.Paired

/-! Lifting a first-order construction at two specified nullities. -/

noncomputable section
namespace Gross.Bilateral

open Module Matrix CrossBlock MvPolynomial
open scoped Classical
set_option autoImplicit false

abbrev Place (S Z : Type) := S ⊕ Z
abbrev Key (S Z O : Type) := ((S ⊕ Z) ⊕ O) × (S ⊕ Z)
abbrev Pol (S Z O F : Type) [Field F] := MvPolynomial (Key S Z O) F

variable {S Z O K F I T A B : Type} [Field K] [Field F] [Algebra F K]

def indeterminates (S Z O F : Type) [Field F] : Square S Z (Pol S Z O F) :=
  Matrix.of fun i j => X (.inl i,j)

variable [Fintype S] [Fintype Z] [Fintype I] [Fintype T]

/-- Data required of the linear construction. The diagonal, changes
of basis and the base matrix specify no generic rank conclusions. -/
structure Plan (S Z O I T A B F : Type) [Fintype S] [Fintype Z] [Fintype I] [Fintype T]
    [Field F] where
  center : Square S Z F
  b : Base (S ⊕ Z) I T (Pol S Z O F)
  same : b.N = center.map C
  d : S → Pol S Z O F
  w : Step b (indeterminates S Z O F - diagonal Z d)
  hd : ∀ i, d i ∈ Change.origin _ F
  hh : ∀ i j, w.H i j ∈ Change.origin _ F
  hj : ∀ i j, w.J i j ∈ Change.origin _ F
  hr : ∀ z i, w.right (.inr z) i = 0
  hl : ∀ z i, w.left i (.inr z) = 0
  initial : ∀ i, mark b.U i = 1
  fixedD : A ↪ S
  fixedV : (I ⊕ B) ↪ S
  sd : ∀ i, d (fixedD i) = 0
  sv : ∀ i, mark w.right (fixedV i) = 1

namespace Plan

variable (l : Plan S Z O I T A B F)

lemma error (i j : S ⊕ Z) : l.w.noise i j ∈ Change.origin _ F ^ 2 := by
  apply noise_mem l.w _ _ l.hh l.hj
  intro u v
  apply Ideal.sub_mem _ (Change.var _)
  by_cases h : u = v
  · subst u
    cases v
    · simpa [diagonal] using l.hd _
    · simp [diagonal]
  · simp [diagonal,h]

def transform : Key S Z O → Pol S Z O F
  | (.inl i,j) => l.w.matrix i j + diagonal Z l.d i j
  | (.inr o,j) => X (.inr o,j)

theorem independent : AlgebraicIndependent F l.transform := by
  let c : Key S Z O → F := fun a => Sum.elim (fun i => l.center i a.2) (fun _ => 0) a.1
  let q : Key S Z O → Pol S Z O F := fun a =>
    Sum.elim (fun i => l.w.noise i a.2) (fun _ => 0) a.1
  have hh (a) : q a ∈ Change.origin _ F ^ 2 := by
    rcases a with ⟨i|o,j⟩
    · exact l.error _ _
    · exact (Change.origin _ _ ^ 2).zero_mem
  have he : l.transform = fun a => C (c a) + X a + q a := by
    funext a
    rcases a with ⟨i|o,j⟩
    · simp only [transform,c,q,Sum.elim_inl,Step.noise,Matrix.sub_apply,Matrix.add_apply,
        l.same,Matrix.map_apply,indeterminates,Matrix.of_apply]
      abel
    · simp [transform,c,q]
  rw [he]
  exact Change.independent c q hh

lemma marked_ne (i : S) : mark l.w.right i ≠ 0 := by
  have hk : Change.origin (Key S Z O) F ≤ RingHom.ker (eval (0 : Key S Z O → F)) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨j,rfl⟩
    simp
  have he : mark l.w.right i = 1 + ∑ j, l.w.H (.inl i) j := by
    rw [← l.initial i]
    simp [mark,Step.right,Finset.sum_add_distrib]
  have h : (∑ j, l.w.H (.inl i) j) ∈ RingHom.ker (eval (0 : Key S Z O → F)) :=
    hk ((Change.origin _ _).sum_mem fun j _ => l.hh _ _)
  rw [RingHom.mem_ker] at h
  intro hz
  have hm := congrArg (eval (0 : Key S Z O → F)) (hz.symm.trans he)
  rw [map_zero,map_add,map_one,h,add_zero] at hm
  exact zero_ne_one hm

lemma extra (i : I) (o : O) :
    (∑ s, l.transform (.inr o,.inl s) * mark l.w.right s) ≠ 0 := by
  let u : Key S Z O → F := fun a => if a.2 = .inl (l.fixedV (.inl i)) then 1 else 0
  intro he
  have h := congrArg (eval u) he
  simp only [map_sum,map_mul,transform,eval_X,map_zero,u,Sum.inl.injEq,ite_mul,one_mul,
    zero_mul] at h
  simp [l.sv] at h

variable (g : Pol S Z O F →+* K)

omit [Algebra F K] in
lemma kernel (M : Square S Z K)
    (he : ∀ i j, g (l.transform (.inl i,j)) = M i j) :
    (M - diagonal Z (g ∘ l.d)) * l.w.right.map g = 0 ∧
      l.w.left.map g * (M - diagonal Z (g ∘ l.d)) = 0 := by
  have hm : M - diagonal Z (g ∘ l.d) = l.w.matrix.map g := by
    rw [← diagonal_map]
    ext i j
    rw [Matrix.sub_apply,← he,transform,map_add,Matrix.map_apply,Matrix.map_apply,
      add_sub_cancel_right]
  rw [hm,← Matrix.map_mul,← Matrix.map_mul,l.w.right_kernel,l.w.left_kernel]
  simp

omit [Algebra F K] in
lemma realized (M : Square S Z K)
    (he : ∀ i j, g (l.transform (.inl i,j)) = M i j) :
    Fintype.card I ≤ finrank K (solution (rect M) (g ∘ l.d)) ∧
    Fintype.card T ≤ finrank K (solution (rect Mᵀ) (g ∘ l.d)) ∧
    g ∘ mark l.w.right ∈ solution (rect M) (g ∘ l.d) := by
  obtain ⟨h1,h2⟩ := l.kernel g M he
  have hR := witnessed M (g ∘ l.d) (l.w.right.map g) (l.b.L.map g)
    (by rw [← Matrix.map_mul,l.w.l_right]; simp) h1 (by intro z i; simp [l.hr])
  have hL := witnessed Mᵀ (g ∘ l.d) (l.w.left.map g)ᵀ (l.b.G.map g)ᵀ
    (by rw [← transpose_mul,← Matrix.map_mul,l.w.left_g]; simp)
    (by simpa [transpose_mul,transpose_sub,diagonal] using congrArg Matrix.transpose h2)
    (by intro z i; simp [l.hl])
  refine ⟨hR.1,hL.1,?_⟩
  simpa [mark,Function.comp_def,map_sum] using hR.2

end Plan
end Gross.Bilateral
