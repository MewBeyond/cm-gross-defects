import Gross.LayerCyclic
import Mathlib.LinearAlgebra.Isomorphisms

/-! The finite localisation quotient is isomorphic to the ideal
of all pivot values. Attaining the full ring is equivalent to giving
a second character with ordered minor one. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Submodule
variable {R k : Type} [CommRing R] [CommRing k] [Nontrivial k] {M : M4 R}
variable (ρ : ResidueMap R k) (B : Data M)

def values (M : M4 R) (x : Point R) : Submodule R R :=
  LinearMap.range ((pivot x).comp (localSpace M x).subtype)

lemma mem_values {x : Point R} {a : R} :
    a ∈ values M x ↔ ∃ y ∈ localSpace M x, pivot x y = a := by
  constructor
  · rintro ⟨y,he⟩
    exact ⟨y.val,y.property,he⟩
  · rintro ⟨y,h,e⟩
    exact ⟨⟨y,h⟩,e⟩

lemma maximal_iff {x : Point R} : Maximal M x ↔ values M x = ⊤ := by
  change (∃ y ∈ localSpace M x, pivot x y = 1) ↔ _
  rw [← mem_values]
  constructor
  · intro h
    apply eq_top_iff.mpr
    intro a _
    simpa using (values M x).smul_mem a h
  · intro h
    rw [h]
    trivial

include ρ B in
theorem presentation (hd : IsUnit (pf 0 1 B.D)) {x : Point R} (hx : Primitive x) :
    Nonempty (CoinDual M x ≃ₗ[R] values M x) := by
  let f := (pivot x).comp (localSpace M x).subtype
  have h : LinearMap.ker f = (span R {x}).comap (localSpace M x).subtype := by
    ext y
    rw [LinearMap.mem_ker,mem_comap,mem_span_singleton]
    change pivot x y.val = 0 ↔ ∃ c : R, c • x = y.val
    rw [pivot_kernel ρ B hd hx y.property]
    exact exists_congr fun _ => eq_comm
  unfold CoinDual
  rw [← h]
  exact ⟨f.quotKerEquivRange⟩

include ρ B in
theorem trivial_quotient (hd : IsUnit (pf 0 1 B.D)) (hu : ∀ c, IsUnit (B.pol c))
    {x : Point R} (hx : Primitive x) : Subsingleton (CoinDual M x) := by
  have he : values M x = ⊥ := by
    apply eq_bot_iff.mpr
    intro a ha
    obtain ⟨y,hy,rfl⟩ := mem_values.mp ha
    exact (pivot_kernel ρ B hd hx hy).mpr (no_slope ρ B hd hu hx hy)
  obtain ⟨e⟩ := presentation ρ B hd hx
  constructor
  intro u v
  apply e.injective
  apply Subtype.ext
  have z (w : values M x) : w.val = 0 := by
    exact (show w.val ∈ (⊥ : Submodule R R) from he.le w.property)
  exact (z _).trans (z _).symm

end Gross.Layer
