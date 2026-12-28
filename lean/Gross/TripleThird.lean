import Gross.TripleJacobi

/-! Horizontal relations and redundant tensors in the third graded term. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Function
variable {R Y : Type} [CommRing R] [AddCommGroup Y] [Module R Y]


variable (ψ : Ambient R →ₗ[R] (R × R) →ₗ[R] Y)

lemma vanishes (h : jac ψ) (x : Ambient R) :
    ψ x = 0 ↔ component₁ ψ x.2.1 = 0 ∧ component₂ ψ x.2.2 = 0 := by
  constructor
  · intro hx
    rw [← side₁ ψ h,← side₂ ψ h,hx]
    exact ⟨rfl,rfl⟩
  · rintro ⟨ha,hb⟩
    apply LinearMap.ext
    intro v
    rw [split_jacobi ψ h,ha,hb,smul_zero,smul_zero,zero_add]
    rfl

theorem redundant (h : jac ψ) (x y z : Ambient R) (hy : ψ y = 0) (hz : ψ z = 0) :
    ψ x (areas y z) = 0 := by
  have hh := h x y z
  simpa [hy,hz] using hh

def extend (f g : (R × R) →ₗ[R] Y) :
    Ambient R →ₗ[R] (R × R) →ₗ[R] Y where
  toFun x :=
    { toFun := fun v => v.1 • f x.2.1 + v.2 • g x.2.2
      map_add' v w := by simp [add_smul,add_add_add_comm]
      map_smul' c v := by simp [smul_add,smul_smul] }
  map_add' x y := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,Prod.snd_add,
      Prod.fst_add,map_add,smul_add]
    exact add_add_add_comm _ _ _ _
  map_smul' c x := by
    apply LinearMap.ext
    intro v
    simp only [LinearMap.coe_mk,AddHom.coe_mk,LinearMap.smul_apply,Prod.smul_snd,
      Prod.smul_fst,map_smul,smul_add,smul_smul,RingHom.id_apply,mul_comm _ c]

lemma extend_jac (f g : (R × R) →ₗ[R] Y) : jac (extend f g) :=
  (jacobi_iff _).mpr ⟨f,g,fun _ _ => rfl⟩

def thirdEquiv (H : Set (Ambient R)) :
    {φ : Ambient R →ₗ[R] (R × R) →ₗ[R] Y // jac φ ∧ ∀ x ∈ H, φ x = 0} ≃
      {f : (R × R) →ₗ[R] Y // ∀ x ∈ H, f x.2.1 = 0} ×
      {g : (R × R) →ₗ[R] Y // ∀ x ∈ H, g x.2.2 = 0} where
  toFun φ :=
    (⟨component₁ φ.val,fun x hx => ((vanishes φ.val φ.2.1 x).mp (φ.2.2 x hx)).1⟩,
     ⟨component₂ φ.val,fun x hx => ((vanishes φ.val φ.2.1 x).mp (φ.2.2 x hx)).2⟩)
  invFun t := ⟨extend t.1.val t.2.val,extend_jac _ _,fun x hx => by
    apply LinearMap.ext
    intro v
    change v.1 • t.1.val x.2.1 + v.2 • t.2.val x.2.2 = 0
    rw [t.1.2 x hx,t.2.2 x hx,smul_zero,smul_zero,zero_add]⟩
  left_inv φ := by
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro v
    exact (split_jacobi φ.val φ.2.1 x v).symm
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change (1:R) • t.1.val x + (0:R) • t.2.val 0 = t.1.val x
      simp
    · apply Subtype.ext
      apply LinearMap.ext
      intro x
      change (0:R) • t.1.val 0 + (1:R) • t.2.val x = t.2.val x
      simp

theorem third_zero (H : Set (Ambient R)) (h : jac ψ) (hv : ∀ x ∈ H, ψ x = 0)
    (ha : ∀ x : R × R, ∃ y ∈ H, y.2.1 = x)
    (hb : ∀ x : R × R, ∃ y ∈ H, y.2.2 = x) : ψ = 0 := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.zero_apply,vanishes ψ h]
  obtain ⟨y,hy,he⟩ := ha x.2.1
  obtain ⟨z,hz,hf⟩ := hb x.2.2
  rw [← he,← hf]
  exact ⟨((vanishes ψ h _).mp (hv y hy)).1,((vanishes ψ h _).mp (hv z hz)).2⟩

end Gross.Triple
