import Gross.Bounds

/-! Lower and upper transcendence degree bounds in terms of finite lists. -/

noncomputable section
namespace Gross

open Module Finset
open scoped Classical
set_option autoImplicit false

variable {S Z K T F : Type} [Field K] [Field F] [Algebra F K]
  {x : S → K} {y : T → K} {a b n : ℕ}

def Fits (F : Type) [Field F] [Algebra F K] (x : S → K) (n : ℕ) : Prop :=
  ∃ (J : Type) (inst : Fintype J), letI := inst; ∃ g : J → K,
    Fintype.card J ≤ n ∧ ∀ i, x i ∈ known F (Set.range g)

def ExactCost (F : Type) [Field F] [Algebra F K] (x : S → K) (n : ℕ) : Prop :=
  Costs F x n ∧ Fits F x n

lemma Fits.bound (h : Fits F x n) (hl : Costs F x a) : a ≤ n := by
  obtain ⟨J,inst,g,hg,he⟩ := h
  letI := inst
  exact (hl J g he).trans hg

lemma Fits.join (hx : Fits F x a) (hy : Fits F y b) :
    Fits F (Sum.elim x y) (a+b) := by
  obtain ⟨I,inst,g,hg,he⟩ := hx
  obtain ⟨J,inst',f,hf,ht⟩ := hy
  letI := inst
  letI := inst'
  refine ⟨I ⊕ J,inferInstance,Sum.elim g f,by rw [Fintype.card_sum]; omega,?_⟩
  rintro (i|j)
  · apply known_mono _ (he i)
    rintro _ ⟨t,rfl⟩
    exact ⟨.inl t,rfl⟩
  · apply known_mono _ (ht j)
    rintro _ ⟨t,rfl⟩
    exact ⟨.inr t,rfl⟩

lemma exact_of_join (h : Costs F (Sum.elim x y) (a+b))
    (hx : Fits F x a) (hy : Fits F y b) :
    ExactCost F x a ∧ ExactCost F y b ∧ ExactCost F (Sum.elim x y) (a+b) := by
  refine ⟨⟨?_,hx⟩,⟨?_,hy⟩,h,hx.join hy⟩
  · intro I inst g hg
    exact Nat.le_of_add_le_add_right
      (((show Fits F x (Fintype.card I) from ⟨I,inst,g,le_rfl,hg⟩).join hy).bound h)
  · intro J inst g hg
    exact Nat.le_of_add_le_add_left
      ((hx.join (show Fits F y (Fintype.card J) from ⟨J,inst,g,le_rfl,hg⟩)).bound h)

lemma fits_free [Fintype S] [Fintype T] (p : T → S) (hp : Function.Injective p)
    (h : ∀ j, x (p j) ∈ known F ∅) (size : Fintype.card S ≤ n + Fintype.card T) :
    Fits F x n := by
  have hc := spare_count hp
  refine ⟨spare p,inferInstance,fun i => x i,by rw [Fintype.card_coe]; omega,?_⟩
  intro i
  by_cases he : i ∈ univ.image p
  · obtain ⟨j,_,rfl⟩ := mem_image.mp he
    exact known_mono (Set.empty_subset _) (h j)
  exact known_mem F ⟨⟨i,mem_sdiff.mpr ⟨mem_univ _,he⟩⟩,rfl⟩

variable [Fintype S] [Fintype Z]

/-- The same budget pins down the nullity and both marginal degrees. -/
theorem equality_case {M : Matrix (S ⊕ Z) S K} (hm : Generic F M)
    {d v : S → K} {k : ℕ} (hk : 0 < k)
    (hv : v ∈ solution M d) (hn : ∀ i, v i ≠ 0)
    (hl : k ≤ finrank K (solution M d))
    (hd : Fits F d a) (hw : Fits F v b)
    (total : a+b = Fintype.card S + k*(k + Fintype.card Z - 1)) :
    finrank K (solution M d) = k ∧
    ExactCost F d a ∧ ExactCost F v b ∧ ExactCost F (Sum.elim d v) (a+b) := by
  have hc := joint_cost M d hm v hv hn (by omega)
  have hm' := (hd.join hw).bound hc
  rw [total] at hm'
  have he : finrank K (solution M d) = k := by
    by_contra! hne
    have ht : k + Fintype.card Z - 1 <
        finrank K (solution M d) + Fintype.card Z - 1 := by omega
    have h1 := Nat.mul_lt_mul_of_pos_left ht hk
    have h2 := Nat.mul_le_mul_right (finrank K (solution M d) + Fintype.card Z - 1) hl
    omega
  refine ⟨he,exact_of_join ?_ hd hw⟩
  rw [total,← he]
  exact hc

end Gross
