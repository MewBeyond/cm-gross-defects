import Gross.Pair

/-!
Paired restrictions at a split prime.  The scalar is the cyclotomic
coordinate.  No regularity is imposed on the anticyclotomic support.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K I : Type*} [Field K]

/-- An anticyclotomic character in coordinates. -/
def localPair (A : (I → K) →ₗ[K] (I → K)) (i : I) :
    (I → K) →ₗ[K] K × K :=
  (LinearMap.proj i).prod ((LinearMap.proj i).comp A)

def signed (A : (I → K) →ₗ[K] (I → K)) (i : I × Bool) :
    K × (I → K) →ₗ[K] K × K :=
  let z := (LinearMap.snd K K (I → K))
  let a := (LinearMap.fst K K (I → K)).prod (0 : K × (I → K) →ₗ[K] K)
  if i.2 then a + (localPair A i.1).comp z else a - (localPair A i.1).comp z

variable (A : (I → K) →ₗ[K] (I → K))

@[simp] lemma plus_apply (a : K) (x : I → K) (i : I) :
    signed A (i,true) (a,x) = (a + x i,A x i) := by
  simp [signed,localPair]

@[simp] lemma minus_apply (a : K) (x : I → K) (i : I) :
    signed A (i,false) (a,x) = (a - x i,-A x i) := by
  simp [signed,localPair]

@[simp] lemma localPair_apply (x : I → K) (i : I) :
    localPair A i x = (x i,A x i) := rfl

lemma anti_iff (x y : I → K) :
    ((0:K),y) ∈ fiber (signed A) (0,x) ↔ y ∈ fiber (localPair A) x := by
  constructor
  · intro h i
    simpa using h (i,true)
  · intro h
    rintro ⟨i,b⟩
    obtain ⟨a,ha⟩ := h i
    rw [localPair_apply,localPair_apply] at ha
    cases b
    · refine ⟨a,?_⟩
      simpa using congrArg Neg.neg ha
    · exact ⟨a,by simpa using ha⟩

lemma axis [CharZero K] {a b : K} {x y : I → K}
    (h : (b,y) ∈ fiber (signed A) (a,x)) : a • A y = b • A x := by
  ext i
  have hp := cross (h (i,true))
  have hm := cross (h (i,false))
  simp only [plus_apply,minus_apply] at hp hm
  simp only [Pi.smul_apply,smul_eq_mul]
  apply mul_left_cancel₀ (show (2:K) ≠ 0 from two_ne_zero)
  linear_combination hp - hm

variable [CharZero K] {A} (hinj : Function.Injective A)
include hinj

lemma transverse {a b : K} {x y : I → K} (h : (b,y) ∈ fiber (signed A) (a,x)) :
    a • y = b • x := by
  apply hinj
  rw [map_smul,map_smul]
  exact axis A h

theorem mixed [Finite I] {a : K} (ha : a ≠ 0) (x : I → K) :
    defect (signed A) (a,x) = 0 := by
  refine (defect_zero_iff (fun e => ha (congrArg Prod.fst e))).mpr ?_
  rintro ⟨b,y⟩ h
  exact ⟨b/a, Prod.ext (div_mul_cancel₀ _ ha).symm
    (show y = (b/a) • x by
      rw [div_eq_inv_mul,mul_smul,← transverse hinj h,inv_smul_smul₀ ha])⟩

lemma anti_full {b : K} {x y : I → K} (hx : x ≠ 0) :
    (b,y) ∈ fiber (signed A) (0,x) ↔ b = 0 ∧ y ∈ fiber (localPair A) x := by
  constructor
  · intro h
    have t := transverse hinj h
    rw [zero_smul] at t
    have e := (smul_eq_zero.mp t.symm).resolve_right hx
    subst b
    exact ⟨rfl,(anti_iff A x y).mp h⟩
  · rintro ⟨rfl,h⟩
    exact (anti_iff A x y).mpr h

def antiEquiv (hinj : Function.Injective A) {x : I → K} (hx : x ≠ 0) :
    fiber (signed A) (0,x) ≃ₗ[K] fiber (localPair A) x where
  toFun y := ⟨y.val.2, ((anti_full hinj hx).mp y.2).2⟩
  invFun y := ⟨(0,y.val), (anti_iff A x y.val).mpr y.2⟩
  left_inv y := Subtype.ext (Prod.ext ((anti_full hinj hx).mp y.2).1.symm rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem anti {x : I → K} (hx : x ≠ 0) :
    defect (signed A) (0,x) = defect (localPair A) x := by
  rw [defect,defect,(antiEquiv hinj hx).finrank_eq]

end Gross
