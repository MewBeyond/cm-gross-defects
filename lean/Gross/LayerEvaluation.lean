import Gross.LayerGroups

/-! Quotient duality for a surjective pairing and the inverse image of
the annihilator of a submodule. -/

noncomputable section
namespace Gross.Layer

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Module Submodule Function

variable {R V A : Type} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup A] [Module R A]
    (f : V →ₗ[R] Dual R A) (P : Submodule R V) (Q : Submodule R A)
    (h : ∀ y, Q ≤ LinearMap.ker (f y) ↔ y ∈ P)

include h

def restriction : P →ₗ[R] Dual R (A ⧸ Q) where
  toFun y := Q.liftQ (f y.val) ((h y.val).mpr y.property)
  map_add' y z := by
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := Q.mkQ_surjective v
    exact LinearMap.congr_fun (map_add f y.val z.val) a
  map_smul' c y := by
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := Q.mkQ_surjective v
    exact LinearMap.congr_fun (map_smul f c y.val) a

lemma restriction_apply (y : P) (a : A) :
    restriction f P Q h y (Q.mkQ a) = f y.val a := rfl

theorem restriction_surjective (hs : Surjective f) :
    Surjective (restriction f P Q h) := by
  intro χ
  obtain ⟨y,hy⟩ := hs (χ.comp Q.mkQ)
  have hp : y ∈ P := by
    rw [← h,hy]
    intro a ha
    have he : Q.mkQ a = 0 := by
      rw [← LinearMap.mem_ker,ker_mkQ]
      exact ha
    rw [LinearMap.mem_ker,LinearMap.comp_apply,he,map_zero]
  refine ⟨⟨y,hp⟩,LinearMap.ext fun v => ?_⟩
  obtain ⟨a,rfl⟩ := Q.mkQ_surjective v
  exact LinearMap.congr_fun hy a

lemma restriction_ker :
    LinearMap.ker (restriction f P Q h) = (LinearMap.ker f).comap P.subtype := by
  ext y
  rw [LinearMap.mem_ker,mem_comap,LinearMap.mem_ker]
  change _ ↔ f y.val = 0
  constructor
  · intro he
    apply LinearMap.ext
    intro a
    rw [← restriction_apply f P Q h y,he]
    rfl
  · intro he
    apply LinearMap.ext
    intro v
    obtain ⟨a,rfl⟩ := Q.mkQ_surjective v
    rw [restriction_apply,he]
    rfl

theorem dual_from_pairing (hs : Surjective f) (T : Submodule R V) (he : LinearMap.ker f = T) :
    Nonempty ((P ⧸ T.comap P.subtype) ≃ₗ[R] Dual R (A ⧸ Q)) := by
  rw [← he,← restriction_ker f P Q h]
  exact ⟨(restriction f P Q h).quotKerEquivOfSurjective (restriction_surjective f P Q h hs)⟩

end Gross.Layer
