import Gross.WeakBlock

/-! Relative degree bounds with the true fibre and the exterior kernel
specified simultaneously. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {R : Matrix I I K}

def TwoBounds (F : Type) [Field F] [Algebra F K] (R : Matrix I I K) (x : I → K) : Prop :=
  let k := defect (signed R.mulVecLin) (0,x) + 1
  let z := Fintype.card (Silent R.mulVecLin x)
  let w := finrank K (relaxed (signed R.mulVecLin) (0,x))
  let s := Fintype.card (Active x)
  let q := k*(k+z) + (w-z)*(w-k)
  k ≤ w ∧ z ≤ w ∧ q ≤ s ∧ (w-z)*w ≤ s ∧ Costs F (ratio R x) q ∧
    ∀ a : K, a ≠ 0 → Costs F (a • keep x x) (q-k) ∧
      Costs F (Sum.elim (ratio R x) (a • keep x x)) (s+(q-k))

variable [CharZero K]

section
variable {A : (I → K) →ₗ[K] (I → K)} (hi : Function.Injective A)

include hi

omit [Fintype I] in
lemma weak_axis {a b : K} {x y : I → K} (h : (b,y) ∈ relaxed (signed A) (a,x)) :
    a • y = b • x := by
  apply hi
  rw [map_smul,map_smul]
  ext i
  have hp := mem_relaxed.mp h (i,true)
  have hm := mem_relaxed.mp h (i,false)
  simp only [plus_apply,minus_apply] at hp hm
  simp only [Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (show (2:K) ≠ 0 from two_ne_zero)
  linear_combination hp - hm

theorem weak_mixed {a : K} (ha : a ≠ 0) (x : I → K) :
    finrank K (relaxed (signed A) (a,x)) = 1 := by
  have hn : (a,x) ≠ 0 := fun e => ha (congrArg Prod.fst e)
  have e : relaxed (signed A) (a,x) = fiber (signed A) (a,x) := by
    apply le_antisymm _ (relax _ _)
    rintro ⟨b,y⟩ h
    have he : (b,y) = (b/a) • (a,x) :=
      Prod.ext (div_mul_cancel₀ _ ha).symm
        (show y = (b/a) • x by
          rw [div_eq_inv_mul,mul_smul,← weak_axis hi h,inv_smul_smul₀ ha])
    rw [he]
    exact (fiber _ _).smul_mem _ (self_mem _ _)
  rw [e,size_fiber _ hn,mixed hi ha]

omit [Fintype I] in
lemma weak_minus {b : K} {x y : I → K} (hx : x ≠ 0) :
    (b,y) ∈ relaxed (signed A) (0,x) ↔ b = 0 ∧ y ∈ relaxed (localPair A) x := by
  constructor
  · intro h
    have he := weak_axis hi h
    rw [zero_smul] at he
    have hb := (smul_eq_zero.mp he.symm).resolve_right hx
    subst b
    exact ⟨rfl,mem_relaxed.mpr fun i => by simpa using mem_relaxed.mp h (i,true)⟩
  · rintro ⟨rfl,h⟩
    apply mem_relaxed.mpr
    rintro ⟨i,b⟩
    have e : x i * A y i = A x i * y i := mem_relaxed.mp h i
    cases b <;> simp [e]

omit [Fintype I] in
theorem weak_anti {x : I → K} (hx : x ≠ 0) :
    finrank K (relaxed (signed A) (0,x)) = finrank K (relaxed (localPair A) x) := by
  let l : relaxed (signed A) (0,x) ≃ₗ[K] relaxed (localPair A) x :=
    { toFun := fun y => ⟨y.val.2,((weak_minus hi hx).mp y.2).2⟩
      invFun := fun y => ⟨(0,y.val),(weak_minus hi hx).mpr ⟨rfl,y.2⟩⟩
      left_inv := fun y => Subtype.ext (Prod.ext ((weak_minus hi hx).mp y.2).1.symm rfl)
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact l.finrank_eq

end

omit [CharZero K] in
lemma take_first {S : Type} [Fintype S] {d v : S → K} {n : ℕ}
    (h : Costs F (Sum.elim d v) (Fintype.card S+n)) : Costs F v n := by
  intro H _ g hg
  let u : S ⊕ H → K := Sum.elim d g
  have inc : Set.range g ⊆ Set.range u := by
    rintro _ ⟨j,rfl⟩
    exact ⟨.inr j,rfl⟩
  have e := h _ u (by
    rintro (i|j)
    · exact known_mem F ⟨.inl i,rfl⟩
    · exact known_mono inc (hg j))
  rw [Fintype.card_sum] at e
  exact Nat.le_of_add_le_add_left e

theorem two_bounds (h : Generic F R) (x : I → K) (hx : x ≠ 0) : TwoBounds F R x := by
  let B := block R x
  let C := other R x
  let d := ratio R x
  have hn := generic_pair R x h
  have hv : keep x x ∈ solution B d :=
    (restricted_iff R x (fun _ e => e)).mp (self_mem _ _)
  have he := support_formula R x h.injective hx
  have hw := weak_size R x
  have hk : 1 ≤ finrank K (solution B d) := by rw [← show _ = finrank K (solution B d) from he]; omega
  have hu : finrank K (solution B d) ≤
      finrank K (solution C d) + Fintype.card (Silent R.mulVecLin x) := by
    have e := finrank_mono (relax (localPair R.mulVecLin) x)
    rwa [(restrictEquiv R x).finrank_eq,hw] at e
  have hC : Generic F C := AlgebraicIndependent.comp h
    (fun ij : Live R x × Active x => (ij.2.val,liveRow R x ij.1))
    (fun _ _ e => Prod.ext (live_inj R x (congrArg Prod.snd e)) (Subtype.ext (congrArg Prod.fst e)))
  have hp := CrossBlock.prices B C d hn (fun _ _ => rfl)
  have hl := (hp (keep x x) hv (fun j => j.2) hk hu).1
  dsimp only [TwoBounds]
  rw [he,weak_anti h.injective hx,hw,Nat.add_sub_cancel]
  refine ⟨hu,Nat.le_add_left _ _,hl.card,square_budget C d hC,hl,fun a ha => ?_⟩
  have j := (hp _ ((solution B d).smul_mem a hv)
    (fun j => mul_ne_zero ha j.2) hk hu).2
  exact ⟨take_first j,j⟩

end Gross
