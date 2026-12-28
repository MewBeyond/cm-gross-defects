import Gross.PlaceDensity

/-! Openness of the rank conditions on the space of local unit functionals. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

section RankOpen

variable {K V W X : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
    [NormedAddCommGroup W] [NormedSpace K W]
    [NormedAddCommGroup X] [NormedSpace K X] [FiniteDimensional K X]

lemma wide (f : X →ₗ[K] V →ₗ[K] W) (n : ℕ) :
    IsOpen {x | finrank K (LinearMap.ker (f x)) ≤ n} := by
  let g : X →ₗ[K] (V →L[K] W) := LinearMap.toContinuousLinearMap.toLinearMap.comp f
  have ho : IsOpen {x : X | (↑(finrank K V - n) : Cardinal) ≤
      (g x : V →ₗ[K] W).rank} :=
    (isOpen_setOf_nat_le_rank (𝕜 := K) (E := V) (F := W) (finrank K V - n)).preimage
      g.continuous_of_finiteDimensional
  convert ho using 1
  ext x
  change finrank K (LinearMap.ker (f x)) ≤ n ↔
    (↑(finrank K V - n) : Cardinal) ≤ Module.rank K (LinearMap.range (f x))
  rw [← Module.finrank_eq_rank,Nat.cast_le]
  have e := (f x).finrank_range_add_finrank_ker
  omega

end RankOpen

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))

def family : (I → E) →ₗ[K] ((I → K) →ₗ[K] (T → K)) where
  toFun := test T R B
  map_add' x y := by simpa only [one_smul] using pencil_test T R B x y 1
  map_smul' c x := by
    have z : test T R B 0 = 0 := by
      ext b i
      have e : weights (0 : I → E) b = 0 := funext fun _ => smul_zero _
      rw [value,e,map_zero,map_zero,Pi.zero_apply,mul_zero,sub_zero]
      rfl
    simpa only [z,zero_add,RingHom.id_apply] using pencil_test T R B 0 x c

def plusFamily : (I → E) →ₗ[K] (LinearMap.ker (cutTo (K := K) (Tᶜ))) →ₗ[K] (T → K) where
  toFun x := (family T R B x).comp (LinearMap.ker (cutTo (Tᶜ))).subtype
  map_add' x y := by rw [map_add,LinearMap.add_comp]
  map_smul' c x := by rw [map_smul,LinearMap.smul_comp,RingHom.id_apply]

variable [Fintype I]

lemma zero_kernel {V W : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] (f : V →ₗ[K] W) :
    finrank K (LinearMap.ker f) ≤ 0 ↔ ∀ v : V, f v = 0 → v = 0 := by
  have p : 0 < finrank K (LinearMap.ker f) ↔ ∃ v : LinearMap.ker f, v ≠ 0 :=
    Module.finrank_pos_iff_exists_ne_zero
  constructor
  · intro h v hv
    by_contra he
    exact (not_lt.mpr h) (p.mpr ⟨⟨v,hv⟩,fun q => he (congrArg Subtype.val q)⟩)
  · intro h
    apply not_lt.mp
    rw [p]
    rintro ⟨v,hv⟩
    exact hv (Subtype.ext (h v.val v.2))

set_option synthInstance.maxHeartbeats 200000 in
lemma sharp_iff (p : I) (x : I → E) :
    Sharp T R B x ↔ finrank K (LinearMap.ker (family T R R x)) ≤ width T ∧
      finrank K (LinearMap.ker (plusFamily T R B x)) ≤ 0 := by
  rw [zero_kernel (plusFamily T R B x)]
  constructor
  · rintro ⟨h,g⟩
    refine ⟨h.le,?_⟩
    intro b hb
    exact Subtype.ext (g b.val hb b.2)
  · rintro ⟨h,g⟩
    refine ⟨le_antisymm h (lower T R p x),?_⟩
    intro b he hb
    exact congrArg Subtype.val (g ⟨b,hb⟩ he)

end Gross.Places
