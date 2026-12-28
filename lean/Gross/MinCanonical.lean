import Gross.MinPlanes

/-! The class-three quotient on a submodule without a chosen basis. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R} (B : Data M)

/-- The image of all wedges of elements of the chosen submodule. -/
def twoRelations (S : Set (Vec R)) : Submodule R (R × R) :=
  Submodule.span R {r | ∃ a ∈ S, ∃ b ∈ S, r = value B a b}

/-- Tensor relations before selecting any basis of the chosen submodule. -/
def threeRelations (S : Set (Vec R)) : Submodule R (Double R) :=
  Submodule.span R {r |
    (∃ u ∈ S, ∃ t : R × R, r = purePair t u) ∨
    (∃ a ∈ S, ∃ b ∈ S, ∃ u, r = purePair (value B a b) u) ∨
    (∃ u v w : Vec R, r = cyclic B u v w)}

abbrev Intrinsic (S : Set (Vec R)) :=
  (↥(Submodule.span R S) × ((R × R) ⧸ twoRelations B S)) ×
    (Double R ⧸ threeRelations B S)

variable (x y : Vec R)

lemma both_mem : x ∈ rowSpan x y ∧ y ∈ rowSpan x y :=
  ⟨⟨(1,0),by simp [mix]⟩,⟨(0,1),by simp [mix]⟩⟩

lemma restriction_value (u v : R × R) :
    value B (mix x y u) (mix x y v) = area u v • value B x y := by
  exact Prod.ext (restriction B 1 0 x y u v) (restriction B 0 1 x y u v)

lemma two_on_span : twoRelations B (rowSpan x y) = R ∙ value B x y := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,rfl⟩
    exact mem_span_singleton.mpr ⟨area u v,(restriction_value B x y u v).symm⟩
  apply Submodule.span_le.mpr
  intro v hv
  have e : v = value B x y := Set.mem_singleton_iff.mp hv
  rw [e]
  exact Submodule.subset_span ⟨x,(both_mem x y).1,y,(both_mem x y).2,rfl⟩

lemma three_on_span : threeRelations B (rowSpan x y) = relations3 B x y := by
  unfold threeRelations relations3
  congr 1
  ext v
  simp only [Set.mem_setOf_eq]
  apply or_congr Iff.rfl
  apply or_congr _ Iff.rfl
  constructor
  · rintro ⟨_,⟨r,rfl⟩,_,⟨s,rfl⟩,u,rfl⟩
    refine ⟨area r s • u,?_⟩
    rw [restriction_value]
    change ((area r s • (value B x y).1) • u,(area r s • (value B x y).2) • u) =
      ((value B x y).1 • area r s • u,(value B x y).2 • area r s • u)
    simp only [smul_eq_mul,mul_comm (area r s),mul_smul]
  rintro ⟨u,rfl⟩
  exact ⟨x,(both_mem x y).1,y,(both_mem x y).2,u,rfl⟩

lemma full_span (h : Injective (mix x y)) :
    Nonempty ((↥(Submodule.span R (rowSpan x y))) ≃ₗ[R] (R × R)) := by
  have hr : Submodule.span R (rowSpan x y) = LinearMap.range (comb x y) := by
    apply le_antisymm
    · exact Submodule.span_le.mpr fun _ ha => ha
    exact fun _ ha => Submodule.subset_span ha
  rw [hr]
  exact ⟨(LinearEquiv.ofInjective (comb x y) h).symm⟩

theorem intrinsic_equiv (h : Injective (mix x y)) :
    Nonempty (Intrinsic B (rowSpan x y) ≃ₗ[R] Model B x y) := by
  obtain ⟨f⟩ := full_span x y h
  unfold Intrinsic
  rw [two_on_span,three_on_span]
  exact ⟨(f.prodCongr (LinearEquiv.refl _ _)).prodCongr (LinearEquiv.refl _ _)⟩

end Gross.Minimum
