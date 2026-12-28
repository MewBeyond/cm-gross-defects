import Gross.Frames
import Mathlib.LinearAlgebra.Quotient.Basic

/-! The signed localization fibre, now over any commutative ring.
Local proportionality is kept even at zero divisors. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

abbrev Vec (R : Type) := Four → R
abbrev Point (R : Type) := R × Vec R
abbrev i₀ : Four := (false,false)
abbrev i₁ : Four := (false,true)
abbrev i₂ : Four := (true,false)
abbrev i₃ : Four := (true,true)

variable {R : Type} [CommRing R]

def quad (a b c d : R) : Vec R
  | (false,false) => a
  | (false,true) => b
  | (true,false) => c
  | (true,true) => d

lemma all_four {P : Four → Prop} (a : P i₀) (b : P i₁) (c : P i₂) (d : P i₃) :
    ∀ i, P i := by
  rintro ⟨i,j⟩
  cases i <;> cases j
  · exact a
  · exact b
  · exact c
  · exact d

omit [CommRing R] in
lemma quad_eq (x : Vec R) : quad (x i₀) (x i₁) (x i₂) (x i₃) = x :=
  funext (all_four rfl rfl rfl rfl)

def Primitive (x : Point R) : Prop := IsUnit x.1 ∨ ∃ i, IsUnit (x.2 i)

def place (M : M4 R) (i : Four) (s : Bool) : Point R →ₗ[R] R × R :=
  let u := (LinearMap.fst R R (Vec R)).prod (0 : Point R →ₗ[R] R)
  let v := ((LinearMap.proj i).prod ((LinearMap.proj i).comp M.mulVecLin)).comp
    (LinearMap.snd R R (Vec R))
  if s then u + v else u - v

lemma at_pos (M : M4 R) (x : Point R) (i : Four) :
    place M i true x = (x.1+x.2 i,(M *ᵥ x.2) i) := by simp [place]

lemma at_neg (M : M4 R) (x : Point R) (i : Four) :
    place M i false x = (x.1-x.2 i,-(M *ᵥ x.2) i) := by simp [place]

def localSpace (M : M4 R) (x : Point R) : Submodule R (Point R) where
  carrier := {y | ∀ i s, ∃ c : R, place M i s y = c • place M i s x}
  zero_mem' := fun _ _ => ⟨0,by simp⟩
  add_mem' := by
    intro y z hy hz i s
    obtain ⟨a,ha⟩ := hy i s
    obtain ⟨b,hb⟩ := hz i s
    exact ⟨a+b,by rw [map_add,ha,hb,add_smul]⟩
  smul_mem' := by
    intro c y hy i s
    obtain ⟨a,ha⟩ := hy i s
    exact ⟨c*a,by rw [map_smul,ha,smul_smul]⟩

lemma self (M : M4 R) (x : Point R) : x ∈ localSpace M x :=
  fun _ _ => ⟨1,(one_smul _ _).symm⟩

def pivot (x : Point R) : Point R →ₗ[R] R where
  toFun y := x.2 i₀ * y.2 i₁ - x.2 i₁ * y.2 i₀
  map_add' y z := by simp; ring
  map_smul' a y := by simp; ring

def Maximal (M : M4 R) (x : Point R) :=
  ∃ y ∈ localSpace M x, pivot x y = 1

abbrev CoinDual (M : M4 R) (x : Point R) :=
  (localSpace M x) ⧸ (Submodule.span R {x}).comap (localSpace M x).subtype

lemma uncancel {c x y : R} (hc : IsUnit c) (h : c*x = c*y) : x = y :=
  hc.mul_right_inj.mp h

lemma unit_zero {c x : R} (hc : IsUnit c) (h : c*x = 0) : x = 0 :=
  uncancel hc (h.trans (mul_zero c).symm)

lemma vec_injective {M : M4 R} (h : IsUnit M) : Injective (fun x => M *ᵥ x) := by
  intro x y he
  obtain ⟨u,rfl⟩ := h
  have he' := congrArg ((↑u⁻¹ : M4 R) *ᵥ ·) he
  simpa only [Matrix.mulVec_mulVec,Units.inv_mul,one_mulVec] using he'

lemma equations {M : M4 R} (hm : IsUnit M) (h2 : IsUnit (2:R))
    {x y : Point R} (h : y ∈ localSpace M x) :
    (∀ i, x.1*y.2 i = y.1*x.2 i) ∧
    ∀ i, x.2 i * (M *ᵥ y.2) i = y.2 i * (M *ᵥ x.2) i := by
  have hh (i : Four) : x.1 * (M *ᵥ y.2) i = y.1 * (M *ᵥ x.2) i ∧
      x.2 i * (M *ᵥ y.2) i = y.2 i * (M *ᵥ x.2) i := by
    obtain ⟨c,hc⟩ := h i true
    obtain ⟨d,hd⟩ := h i false
    rw [at_pos,at_pos] at hc
    rw [at_neg,at_neg] at hd
    simp only [Prod.smul_mk,Prod.mk.injEq,smul_eq_mul] at hc hd
    have h₁ : (x.1+x.2 i)*(M *ᵥ y.2) i = (y.1+y.2 i)*(M *ᵥ x.2) i := by
      rw [hc.1,hc.2]
      ring
    have h₂ : (x.1-x.2 i)*(M *ᵥ y.2) i = (y.1-y.2 i)*(M *ᵥ x.2) i := by
      linear_combination -(x.1-x.2 i)*hd.2 - (M *ᵥ x.2) i * hd.1
    constructor
    · apply uncancel h2
      linear_combination h₁ + h₂
    · apply uncancel h2
      linear_combination h₁ - h₂
  have e : x.1 • y.2 = y.1 • x.2 := by
    apply vec_injective hm
    change M *ᵥ (x.1 • y.2) = M *ᵥ (y.1 • x.2)
    rw [Matrix.mulVec_smul,Matrix.mulVec_smul]
    exact funext fun i => (hh i).1
  exact ⟨fun i => congrFun e i,fun i => (hh i).2⟩

end Gross.Layer
