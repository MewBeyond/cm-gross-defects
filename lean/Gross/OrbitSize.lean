import Gross.Neutral

/-! A nonzero orbit contains a basis and its negatives. We give the
coefficient test explicitly in the oriented coordinate basis. -/

noncomputable section
namespace Gross.Degree

open Module Matrix Submodule
open scoped Classical
set_option autoImplicit false

variable {G I : Type} [Group G] [Fintype I] [DecidableEq I]

/-- In a transitive action with independent signs, choose a signed
permutation sending the positive j-th letter to the positive i-th
letter and reverse the i-th output sign. -/
structure Action (G I : Type) [Group G] [Fintype I] [DecidableEq I] where
  ρ : G →* Matrix I I ℚ
  negative : ∃ c, ρ c = -1
  separate : ∀ i j, ∃ g h, ∀ a b, ρ g a b - ρ h a b =
    if a = i then if b = j then 2 else 0 else 0

variable (A : Action G I)

def orbit (x : I → ℚ) (g : G) : I → ℚ := A.ρ g *ᵥ x

lemma separate_vector (x : I → ℚ) (i j : I) :
    ∃ g h, orbit A x g - orbit A x h = (2*x j) • (Pi.single i 1 : I → ℚ) := by
  obtain ⟨g,h,e⟩ := A.separate i j
  refine ⟨g,h,?_⟩
  funext a
  change (∑ b, A.ρ g a b * x b) - (∑ b, A.ρ h a b * x b) = _
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul,e]
  by_cases ha : a = i
  · subst a
    simp [ite_mul]
  simp [ha]

lemma spans {x : I → ℚ} (hx : x ≠ 0) :
    span ℚ (Set.range (orbit A x)) = ⊤ := by
  obtain ⟨j,hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let U := span ℚ (Set.range (orbit A x))
  have mem (g : G) : orbit A x g ∈ U := subset_span (Set.mem_range_self _)
  have unit (i : I) : (Pi.single i 1 : I → ℚ) ∈ U := by
    obtain ⟨g,h,e⟩ := separate_vector A x i j
    have hh := U.smul_mem (2*x j)⁻¹ (U.sub_mem (mem g) (mem h))
    rwa [e,inv_smul_smul₀ (mul_ne_zero two_ne_zero hj)] at hh
  refine eq_top_iff.mpr ?_
  intro y _
  have e : ∑ i, y i • (Pi.single i 1 : I → ℚ) = y := by
    funext j'
    simp [Finset.sum_apply,Pi.single_apply]
  rw [← e]
  exact U.sum_mem (fun i _ => U.smul_mem _ (unit i))

omit [Fintype I] [DecidableEq I] in
lemma no_opposite {J : Type} [Fintype J] {x : J → I → ℚ}
    (h : LinearIndependent ℚ x) (i j : J) : x i ≠ -x j := by
  intro he
  let c : J → ℚ := fun k => (if i = k then 1 else 0) + (if j = k then 1 else 0)
  have e : ∑ k, c k • x k = 0 := by
    simp only [c,add_smul,Finset.sum_add_distrib,ite_smul,zero_smul,one_smul]
    simp [he]
  have hc := Fintype.linearIndependent_iff.mp h c e i
  by_cases hji : j = i <;> norm_num [c,hji] at hc

theorem doubled {x : I → ℚ} (hx : x ≠ 0) :
    ∃ (J : Type) (inst : Fintype J), letI := inst; ∃ f : J × Bool → G,
      Fintype.card J = Fintype.card I ∧ Function.Injective (orbit A x ∘ f) := by
  obtain ⟨J,b,_,hs,hi⟩ := exists_linearIndependent' ℚ (orbit A x)
  letI := @Fintype.ofFinite J hi.finite
  obtain ⟨c,hc⟩ := A.negative
  let f : J × Bool → G := fun t => if t.2 then c * b t.1 else b t.1
  have neg (j : J) : orbit A x (c * b j) = -orbit A x (b j) := by
    simp [orbit,map_mul,hc,Matrix.neg_mulVec]
  refine ⟨J,inferInstance,f,?_,?_⟩
  · rw [← finrank_span_eq_card hi,hs,spans A hx,finrank_top,finrank_pi]
  rintro ⟨i,a⟩ ⟨j,d⟩ e
  cases a <;> cases d <;> simp only [Function.comp_apply,f,Bool.false_eq_true,
    if_false,if_true,neg,neg_inj] at e
  · exact Prod.ext (hi.injective e) rfl
  · exact (no_opposite hi i j e).elim
  · exact (no_opposite hi j i e.symm).elim
  · exact Prod.ext (hi.injective e) rfl

end Gross.Degree
