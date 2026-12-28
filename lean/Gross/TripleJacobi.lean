import Gross.TripleOdd

/-! The universal three-term relation over the split coefficient ring. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Function
variable {R Y : Type} [CommRing R] [AddCommGroup Y] [Module R Y]


abbrev Ambient (R : Type) := R × (R × R) × (R × R)

def areas (x y : Ambient R) := (area x.2.1 y.2.1,area x.2.2 y.2.2)

lemma plane_id (x y z : R × R) :
    area y z • x - area x z • y + area x y • z = 0 := by
  apply Prod.ext <;>
    simp only [area,Prod.fst_add,Prod.fst_sub,Prod.snd_add,Prod.snd_sub,Prod.smul_fst,
      Prod.smul_snd,Prod.fst_zero,Prod.snd_zero,smul_eq_mul] <;> ring

lemma functional_id (f : (R × R) →ₗ[R] Y) (x y z : R × R) :
    area y z • f x - area x z • f y + area x y • f z = 0 := by
  rw [← map_smul,← map_smul,← map_smul,← map_sub,← map_add,plane_id,map_zero]

def jac (ψ : Ambient R →ₗ[R] (R × R) →ₗ[R] Y) :=
  ∀ x y z, ψ x (areas y z) - ψ y (areas x z) + ψ z (areas x y) = 0

def inc₁ : (R × R) →ₗ[R] Ambient R where
  toFun t := (0,t,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def inc₂ : (R × R) →ₗ[R] Ambient R where
  toFun t := (0,0,t)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

variable (ψ : Ambient R →ₗ[R] (R × R) →ₗ[R] Y)

def component₁ : (R × R) →ₗ[R] Y where
  toFun x := ψ (inc₁ x) (1,0)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

def component₂ : (R × R) →ₗ[R] Y where
  toFun x := ψ (inc₂ x) (0,1)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

lemma side₁ (h : jac ψ) (x : Ambient R) : ψ x (1,0) = component₁ ψ x.2.1 := by
  have he := h (x-inc₁ x.2.1) (inc₁ (1,0)) (inc₁ (0,1))
  have e₁ : areas (x-inc₁ x.2.1) (inc₁ (1,0)) = 0 := by simp [areas,area,inc₁]
  have e₂ : areas (x-inc₁ x.2.1) (inc₁ (0,1)) = 0 := by simp [areas,area,inc₁]
  rw [e₁,e₂,map_zero,map_zero,sub_zero,add_zero,
    show areas (inc₁ ((1,0) : R × R)) (inc₁ (0,1)) = (1,0) by simp [areas,area,inc₁],
    map_sub,LinearMap.sub_apply,sub_eq_zero] at he
  exact he

lemma side₂ (h : jac ψ) (x : Ambient R) : ψ x (0,1) = component₂ ψ x.2.2 := by
  have he := h (x-inc₂ x.2.2) (inc₂ (1,0)) (inc₂ (0,1))
  have e₁ : areas (x-inc₂ x.2.2) (inc₂ (1,0)) = 0 := by simp [areas,area,inc₂]
  have e₂ : areas (x-inc₂ x.2.2) (inc₂ (0,1)) = 0 := by simp [areas,area,inc₂]
  rw [e₁,e₂,map_zero,map_zero,sub_zero,add_zero,
    show areas (inc₂ ((1,0) : R × R)) (inc₂ (0,1)) = (0,1) by simp [areas,area,inc₂],
    map_sub,LinearMap.sub_apply,sub_eq_zero] at he
  exact he

lemma split_jacobi (h : jac ψ) (x : Ambient R) (v : R × R) :
    ψ x v = v.1 • component₁ ψ x.2.1 + v.2 • component₂ ψ x.2.2 := by
  rw [← side₁ ψ h,← side₂ ψ h,← map_smul,← map_smul,← map_add]
  simp

theorem jacobi_iff : jac ψ ↔ ∃ f g : (R × R) →ₗ[R] Y, ∀ x v,
    ψ x v = v.1 • f x.2.1 + v.2 • g x.2.2 := by
  refine ⟨fun h => ⟨_,_,split_jacobi ψ h⟩,?_⟩
  rintro ⟨f,g,h⟩ x y z
  simp only [h,areas]
  have h₁ := functional_id f x.2.1 y.2.1 z.2.1
  have h₂ := functional_id g x.2.2 y.2.2 z.2.2
  rw [add_sub_add_comm,add_add_add_comm,h₁,h₂,zero_add]

end Gross.Triple
