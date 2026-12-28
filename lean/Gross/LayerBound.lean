import Gross.LayerQuotient
import Gross.LayerMaximal
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! Cardinality and cyclicity of the quotient, including the exact
cardinality criterion for primitive classes. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R k : Type} [CommRing R] [CommRing k] [Nontrivial k] {M : M4 R}
variable (ρ : ResidueMap R k) (B : Data M)

lemma order_ideal [Finite R] (I : Submodule R R) :
    Nat.card I ≤ Nat.card R ∧ (Nat.card I = Nat.card R ↔ I = ⊤) := by
  have h : Injective I.subtype := I.subtype_injective
  refine ⟨Nat.card_le_card_of_injective _ h,?_⟩
  constructor
  · intro he
    have hs := (h.bijective_of_nat_card_le he.ge).2
    apply eq_top_iff.mpr
    intro a _
    obtain ⟨v,rfl⟩ := hs a
    exact v.property
  · rintro rfl
    exact Nat.card_congr (Submodule.topEquiv (R := R) (M := R)).toEquiv

include ρ B in
theorem order [Finite R] [IsAddCyclic R] (hd : IsUnit (pf 0 1 B.D))
    {x : Point R} (hx : Primitive x) :
    IsAddCyclic (CoinDual M x) ∧ Nat.card (CoinDual M x) ≤ Nat.card R ∧
    (Nat.card (CoinDual M x) = Nat.card R ↔ Maximal M x) := by
  obtain ⟨e⟩ := presentation ρ B hd hx
  have hi : Injective ((values M x).subtype.comp e.toLinearMap) :=
    (values M x).subtype_injective.comp e.injective
  refine ⟨isAddCyclic_of_injective
    ((values M x).subtype.comp e.toLinearMap).toAddMonoidHom hi,?_⟩
  rw [Nat.card_congr e.toEquiv,maximal_iff]
  exact order_ideal _

include B in
lemma representative {x : Point R} (h : Maximal M x) :
    ∃! c : R, IsUnit c ∧ (c • x).2 i₀ = 1 ∧ Maximal M (c • x) := by
  obtain ⟨u,hu⟩ := B.pivot_unit h
  obtain ⟨y,hy,hp⟩ := h
  have hx : (↑u⁻¹:R)*x.2 i₀ = 1 := by rw [← hu,Units.inv_mul]
  refine ⟨(↑u⁻¹:R),⟨(u⁻¹).isUnit,hx,u.val • y,?_,?_⟩,?_⟩
  · intro i s
    obtain ⟨b,hb⟩ := hy i s
    refine ⟨u.val*b*u.val,?_⟩
    rw [map_smul,hb,map_smul,smul_smul,smul_smul,mul_assoc (u.val*b),
      Units.mul_inv,mul_one]
  · change ((↑u⁻¹:R)*x.2 i₀)*((u:R)*y.2 i₁)-((↑u⁻¹:R)*x.2 i₁)*((u:R)*y.2 i₀) = 1
    rw [mul_mul_mul_comm (↑u⁻¹:R),Units.inv_mul,one_mul,
      mul_mul_mul_comm (↑u⁻¹:R),Units.inv_mul,one_mul]
    exact hp
  · intro c hc
    exact (B.pivot_unit ⟨y,hy,hp⟩).mul_left_inj.mp
      ((show c*x.2 i₀ = 1 from hc.2.1).trans hx.symm)

end Gross.Layer
