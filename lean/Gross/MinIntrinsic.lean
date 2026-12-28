import Gross.MinCanonical

/-! Unconditional minimum, order, type and number of intrinsic quotients. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {n : ℕ} {D : M4 (Coeff n)} (B : Data D) {s : Bool}
    (h : Fits (atPrime n) s B)

include h in
lemma intrinsic_size {x y : Vec (Coeff n)} (hi : Injective (mix x y)) :
    101^(3*(n+1)) ≤ Nat.card (Intrinsic B (rowSpan x y)) ∧
    (Nat.card (Intrinsic B (rowSpan x y)) = 101^(3*(n+1)) ↔ test B x y) ∧
    (Nat.card (Intrinsic B (rowSpan x y)) = 101^(3*(n+1)) →
      Nonempty (Intrinsic B (rowSpan x y) ≃+ Cube (Coeff n))) := by
  obtain ⟨e⟩ := intrinsic_equiv B x y hi
  rw [Nat.card_congr e.toEquiv]
  obtain ⟨hl,he⟩ := bound_model B x y h
  refine ⟨hl,he,fun hm => ?_⟩
  obtain ⟨f⟩ := model_of_test B x y (he.mp hm)
  exact ⟨(e.trans f).toAddEquiv⟩

include h in
lemma intrinsic_count :
    Nat.card (Attaining (Intrinsic B)) = number s * 101^(4*n) := by
  rw [← count_all B h]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro H
  constructor
  · rintro ⟨⟨x,y,hi,rfl⟩,he⟩
    exact ⟨x,y,(intrinsic_size B h hi).2.1.mp he,rfl⟩
  rintro ⟨x,y,ht,rfl⟩
  have hi := changes_unique B ht
  exact ⟨⟨x,y,hi,rfl⟩,(intrinsic_size B h hi).2.1.mpr ht⟩

include h in
lemma intrinsic_min :
    IsLeast (sizes (Intrinsic B)) (101^(3*(n+1))) ∧
    (∀ S, LayerSet S → Nat.card (Intrinsic B S) = 101^(3*(n+1)) →
      Nonempty (Intrinsic B S ≃+ Cube (Coeff n))) ∧
    Nat.card (Attaining (Intrinsic B)) = number s * 101^(4*n) := by
  have cnt := intrinsic_count B h
  refine ⟨⟨?_,?_⟩,?_,cnt⟩
  · have hp : 0 < Nat.card (Attaining (Intrinsic B)) := by
      rw [cnt]
      exact Nat.mul_pos (by cases s <;> decide) (by positivity)
    obtain ⟨⟨S,hS,he⟩⟩ := (Nat.card_pos_iff.mp hp).1
    exact ⟨S,hS,he⟩
  · rintro m ⟨S,⟨x,y,hi,rfl⟩,rfl⟩
    exact (intrinsic_size B h hi).1
  rintro S ⟨x,y,hi,rfl⟩ hS
  exact (intrinsic_size B h hi).2.2 hS

theorem intrinsic (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ B : Data M, ∀ (n : ℕ),
        let A := Intrinsic (B.map (atLevel n))
        IsLeast (sizes A) (101^(3*(n+1))) ∧
        (∀ S, LayerSet S → Nat.card (A S) = 101^(3*(n+1)) →
          Nonempty (A S ≃+ Cube (Coeff n))) ∧
        Nat.card (Attaining A) =
          (if s then 101*100*(101^2-1) else 101*102*(101^2+1)) * 101^(4*n) := by
  obtain ⟨L,hd,he⟩ := Twin.lower s (LogLimit.normalized 101)
  obtain ⟨V,h⟩ := Data.exists_lift red s L hd
  exact ⟨L,he,V,fun n => intrinsic_min _ (h.change n)⟩

end Gross.Minimum
