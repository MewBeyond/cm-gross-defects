import Gross.Bounds

/-! Bounds for every direction of a paired system with independent entries. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


open Finset

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {R : Matrix I I K}

/-- A specialization-free proof by counting the columns. -/
theorem Generic.injective (h : Generic F R) : Function.Injective R.mulVecLin := by
  obtain ⟨J,inst,f,c,hf,hj,hc⟩ := columns R
  letI := inst
  have he := spare_count hf
  have hh := independent_cost h _ (packageCols R f c (spare f))
    (fun j => unpack R f c hc _ _ (fun a => known_mem F (Set.mem_range_self a)) j.2 id j.1)
  simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe] at hh
  have hz : #(spare f) = 0 := by
    rw [← he] at hh
    nlinarith
  have hr := R.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at hr
  rw [Matrix.rank] at hj
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.finrank_eq_zero.mp
  omega

theorem Generic.restrict (h : Generic F R) (x : I → K) : Generic F (block R x) := by
  exact AlgebraicIndependent.comp h
    (fun ij : (Active x ⊕ Silent R.mulVecLin x) × Active x =>
      (liveRow R x ij.1,ij.2.val)) (fun _ _ he =>
        Prod.ext (live_inj R x (congrArg Prod.fst he))
          (Subtype.ext (congrArg Prod.snd he)))

variable [CharZero K]

/-- The budget for the support, the slopes and every rescaling of the direction. -/
def Profile (F : Type) [Field F] [Algebra F K] (R : Matrix I I K) (x : I → K) : Prop :=
  let k := defect (signed R.mulVecLin) (0,x) + 1
  let z := Fintype.card (Silent R.mulVecLin x)
  k * (k+z) ≤ Fintype.card (Active x) ∧ Costs F (ratio R x) (k * (k+z)) ∧
    ∀ t : K, t ≠ 0 → Costs F (t • keep x x) (k * (k+z-1)) ∧
      Costs F (Sum.elim (ratio R x) (t • keep x x))
        (Fintype.card (Active x) + k * (k+z-1))

theorem profile (h : Generic F R) (x : I → K) (hx : x ≠ 0) : Profile F R x := by
  have he := support_formula R x h.injective hx
  have h' := h.restrict x
  unfold Profile
  rw [he]
  refine ⟨square_budget _ _ h',diagonal_cost _ _ h',fun t ht => ?_⟩
  have hm : keep x x ∈ solution (block R x) (ratio R x) :=
    (restricted_iff R x (fun _ e => e)).mp (self_mem _ _)
  have hm' := (solution _ _).smul_mem t hm
  have hn : ∀ i, (t • keep x x) i ≠ 0 := fun i => mul_ne_zero ht i.2
  exact ⟨direction_cost _ _ h' _ hm' hn (by omega),joint_cost _ _ h' _ hm' hn (by omega)⟩

theorem square_bound (h : Generic F R) (x : I → K) (hx : x ≠ 0) :
    (defect (signed R.mulVecLin) (0,x) + 1)^2 ≤ Fintype.card I := by
  have e := (profile h x hx).1.trans (Fintype.card_le_of_injective
    (fun i : Active x => i.val) Subtype.val_injective)
  rw [sq]
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)) e

theorem small (h : Generic F R) (hd : Fintype.card I ≤ 3) (a : K) (x : I → K)
    (hne : (a,x) ≠ 0) : defect (signed R.mulVecLin) (a,x) = 0 := by
  by_cases ha : a = 0
  · subst a
    have hx : x ≠ 0 := fun e => hne (by rw [e]; rfl)
    have e := (square_bound h x hx).trans hd
    nlinarith
  exact mixed h.injective ha x

theorem algebraic_direction (h : Generic F R) (x : I → K) (hx : x ≠ 0)
    (t : K) (ht : t ≠ 0) (ha : ∀ i, t * x i ∈ known F ∅) :
    defect (signed R.mulVecLin) (0,x) = 0 ∧ Fintype.card (Silent R.mulVecLin x) = 0 := by
  have hc := ((profile h x hx).2.2 t ht).1 Empty (fun e => e.elim)
    (fun i => known_mono (Set.empty_subset _) (ha i))
  rw [Fintype.card_empty] at hc
  have hz := Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
  omega

end Gross
