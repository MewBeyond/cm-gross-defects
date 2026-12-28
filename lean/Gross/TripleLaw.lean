import Gross.TripleCorrection

/-! A class-three group law with an arbitrary alternating central correction. -/

noncomputable section
namespace Gross.BCH

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R A V : Type} [CommRing R] [AddCommGroup A] [AddCommGroup V] [Module R A] [Module R V]


structure Law (R A V : Type) [CommRing R] [AddCommGroup A] [AddCommGroup V]
    [Module R A] [Module R V] where
  c : R
  d : R
  half : 2*c = 1
  twelfth : 3*d = c^2
  β : A →ₗ[R] A →ₗ[R] V
  τ : A →ₗ[R] A →ₗ[R] R
  φ : A →ₗ[R] V →ₗ[R] R
  alt : ∀ x, β x x = 0
  alt' : ∀ x, τ x x = 0
  jacobi : ∀ x y z, φ x (β y z) - φ y (β x z) + φ z (β x y) = 0

variable (L : Law R A V)

structure E (L : Law R A V) where
  x : A
  b : V
  z : R

@[ext] lemma E.ext {L : Law R A V} (u v : E L)
    (h : u.x = v.x) (e : u.b = v.b) (k : u.z = v.z) : u = v := by
  cases u
  cases v
  congr

def last (u v : E L) := L.τ u.x v.x + L.φ u.x v.b - L.φ v.x u.b

def compose (u v : E L) : E L :=
  ⟨u.x+v.x,u.b+v.b+L.c • L.β u.x v.x,
  u.z+v.z+L.c*last L u v+L.d*(L.φ u.x (L.β u.x v.x)-L.φ v.x (L.β u.x v.x))⟩

lemma associative (u v w : E L) :
    compose L (compose L u v) w = compose L u (compose L v w) := by
  apply E.ext
  · exact add_assoc _ _ _
  · simp only [compose,map_add,LinearMap.add_apply,smul_add]
    abel
  · simp only [compose,last,map_add,map_smul,smul_eq_mul,LinearMap.add_apply]
    linear_combination -2*L.d*L.jacobi u.x v.x w.x +
      (L.φ w.x (L.β u.x v.x) + L.φ u.x (L.β v.x w.x))*L.twelfth

def neutral : E L := ⟨0,0,0⟩
def negate (u : E L) : E L := ⟨-u.x,-u.b,-u.z⟩

instance group : Group (E L) where
  mul := compose L
  one := neutral L
  inv := negate L
  mul_assoc := associative L
  one_mul u := by
    change compose L (neutral L) u = u
    apply E.ext <;> simp [compose,last,neutral]
  mul_one u := by
    change compose L u (neutral L) = u
    apply E.ext <;> simp [compose,last,neutral]
  inv_mul_cancel u := by
    change compose L (negate L u) u = neutral L
    apply E.ext <;> simp [compose,last,neutral,negate,L.alt,L.alt']

lemma powers (u : E L) (m : ℕ) : u^m = ⟨(m:R) • u.x,(m:R) • u.b,(m:R)*u.z⟩ := by
  induction m with
  | zero => rw [pow_zero,Nat.cast_zero,zero_smul,zero_smul,zero_mul]; rfl
  | succ m ih =>
    rw [pow_succ,ih,Nat.cast_succ]
    change compose L _ _ = _
    apply E.ext
    · simp [compose,add_smul]
    · simp [compose,add_smul,L.alt]
    · simp only [compose,last,map_smul,LinearMap.smul_apply,smul_eq_mul,L.alt,L.alt',
        smul_zero,map_zero]
      ring

lemma exponent (n : ℕ) (hn : (n:R) = 0) (u : E L) : u^n = 1 := by
  rw [powers,hn,zero_smul,zero_smul,zero_mul]
  rfl

end Gross.BCH
