import Gross.ExpRelative
import Gross.DualBounds
import Gross.SmallInputs

/-! The same stored entries suffice in a simultaneous presentation.
The exponential outputs themselves do not count as parameters. -/

noncomputable section
namespace Gross.Exponential

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open CrossBlock Module Submodule

variable {p : ℕ} [Fact p.Prime] {L : Normalized p} {F : Type}
  [Field F] [Algebra F ℚ_[p]] {S T : Type} [Fintype T] {x : S → ℚ_[p]}
  {t : T → ℚ_[p]} {n : ℕ}

theorem from_reading (h : Reads x t n) (h0 : Lower L F t (Fintype.card T)) :
    Lower L F x n := by
  obtain ⟨U,inst,a,hc,he⟩ := h
  letI := inst
  intro J P _ _ y g hy hg
  let u := Sum.elim g a
  let V := Set.range y ∪ Set.range u
  have inc : Set.range y ∪ Set.range g ⊆ V := by
    refine Set.union_subset_union_right _ ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨.inl i,rfl⟩
  have hr := he (known F V) (fun i => known_mono inc (hg (.inl i)))
    (fun i => known_mem F (Or.inr ⟨.inr i,rfl⟩))
  have e := h0 J (P ⊕ U) y u hy (by
    rintro (i|i)
    · exact hr i
    · exact known_mono inc (hg (.inr i)))
  rw [Fintype.card_sum] at e
  omega

lemma marginal {d : T → ℚ_[p]}
    (h : Lower L F (Sum.elim d x) (Fintype.card T + n)) : Lower L F x n := by
  intro J P _ _ y g hy hg
  let u := Sum.elim d g
  have inc : Set.range y ∪ Set.range g ⊆ Set.range y ∪ Set.range u := by
    refine Set.union_subset_union_right _ ?_
    rintro _ ⟨i,rfl⟩
    exact ⟨.inr i,rfl⟩
  have e := h J (T ⊕ P) y u hy (by
    rintro ((i|i)|i)
    · exact known_mem F (Or.inr ⟨.inl i,rfl⟩)
    · exact known_mono inc (hg (.inl i))
    · exact known_mono inc (hg (.inr i)))
  rw [Fintype.card_sum] at e
  exact Nat.le_of_add_le_add_left e

variable {I D : Type} [Fintype I] {R : Matrix I I ℚ_[p]} {b : D → ℚ_[p]}

def Bounds (L : Normalized p) (F : Type) [Field F] [Algebra F ℚ_[p]]
    (R : Matrix I I ℚ_[p]) (x : I → ℚ_[p]) : Prop :=
  let k := defect (signed R.mulVecLin) (0,x) + 1
  let z := Fintype.card (Silent R.mulVecLin x)
  let w := finrank ℚ_[p] (relaxed (signed R.mulVecLin) (0,x))
  let s := Fintype.card (Active x)
  let q := k*(k+z) + (w-z)*(w-k)
  Lower L F (ratio R x) q ∧
    ∀ a : ℚ_[p], a ≠ 0 → Lower L F (a • keep x x) (q-k) ∧
      Lower L F (Sum.elim (ratio R x) (a • keep x x)) (s+(q-k))

theorem bounds (H : Schanuel L) (hb : AlgebraicLogs L b)
    (hr : AlgebraicLogs L (fun i : I × I => R i.1 i.2))
    (h : Generic (IntermediateField.adjoin ℚ (Set.range b)) R)
    (v : I → ℚ_[p]) (hx : v ≠ 0) :
    Bounds L (IntermediateField.adjoin ℚ (Set.range b)) R v := by
  let B := block R v
  let C := other R v
  let d := ratio R v
  have ht : AlgebraicLogs L (entries B C) := by
    rintro (⟨i,j⟩|⟨i,j⟩)
    · exact hr (liveRow R v i,j.val)
    · exact hr (j.val,i.val)
  have hn := relative H hb ht (generic_pair R v h)
  have hv : keep v v ∈ solution B d :=
    (restricted_iff R v (fun _ e => e)).mp (self_mem _ _)
  have he := support_formula R v h.injective hx
  have hw := weak_size R v
  have hk : 1 ≤ finrank ℚ_[p] (solution B d) := by
    rw [← show _ = finrank ℚ_[p] (solution B d) from he]
    omega
  have hu : finrank ℚ_[p] (solution B d) ≤
      finrank ℚ_[p] (solution C d) + Fintype.card (Silent R.mulVecLin v) := by
    have e := finrank_mono (relax (localPair R.mulVecLin) v)
    rwa [(restrictEquiv R v).finrank_eq,hw] at e
  have hp := reading B C d (fun _ _ => rfl)
  have hl := (hp (keep v v) hv (fun j => j.2) hk hu).1
  dsimp only [Bounds]
  rw [he,weak_anti h.injective hx,hw,Nat.add_sub_cancel]
  refine ⟨from_reading hl hn,fun a ha => ?_⟩
  have j := (hp _ ((solution B d).smul_mem a hv)
    (fun j => mul_ne_zero ha j.2) hk hu).2
  have hj := from_reading j hn
  exact ⟨marginal hj,hj⟩

end Gross.Exponential
