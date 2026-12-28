import Gross.LayerMorphism
import Gross.TwinFrames

/-! Numerical data needed for the finite quotient. Vectors a and d
are the tails of the two solutions with first coordinates 10 and 01. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin
set_option maxRecDepth 15000
set_option maxHeartbeats 2100000

abbrev F := ZMod 101

def mat (s : Bool) : M4 F := large 101 (Twin.table s).R

def a (s : Bool) : Vec F :=
  if s then quad 56 84 100 99 else quad 37 92 65 74

def d (s : Bool) : Vec F :=
  if s then quad 90 78 90 80 else quad 40 83 8 13

theorem left_reg (s : Bool) : IsUnit (lhs (mat s)) := by
  cases s
  · exact witnessed _ (large 101
       ((9,0,0,0),(100,55,59,75),(79,44,86,34),(98,64,70,23))) (by decide +kernel)
  · exact witnessed _ (large 101
       ((39,0,0,0),(66,57,67,89),(14,85,54,25),(85,78,65,58))) (by decide +kernel)

def basic (s : Bool) : Data (mat s) where
  regular := (Twin.certified s).choose_spec.reg
  two := isUnit_iff_ne_zero.mpr (by decide +kernel)
  solve := left_reg s
  A := a s
  D := d s
  atA := by cases s <;> exact funext (by decide +kernel)
  atD := by cases s <;> exact funext (by decide +kernel)

variable {R : Type} [CommRing R] {M : M4 R}

def Fits (ρ : ResidueMap R F) (s : Bool) (B : Data M) : Prop :=
  ρ.hom ∘ B.A = a s ∧ ρ.hom ∘ B.D = d s

theorem Data.exists_lift (ρ : ResidueMap R F) (s : Bool) (M : M4 R)
    (h : ρ.hom.mapMatrix M = mat s) :
    ∃ B : Data M, Fits ρ s B := by
  have e : Data (ρ.hom.mapMatrix M) := h.symm ▸ basic s
  obtain ⟨B⟩ := lift_data ρ M e
  refine ⟨B,?_⟩
  suffices hh : ∀ C : Data (ρ.hom.mapMatrix M), C.A = a s ∧ C.D = d s from
    hh (B.map ρ.hom)
  rw [h]
  exact fun C => ⟨agree_A C (basic s),agree_D C (basic s)⟩

def Data.lead (B : Data M) := pf 0 1 B.D
def Data.middle (B : Data M) :=
  B.D i₃ - B.A i₂ + B.A i₀*B.D i₁ + B.D i₀*B.A i₁
def Data.constTerm (B : Data M) := pf 1 0 B.A

lemma Data.quadratic (B : Data M) (z : R) :
    B.pol z = B.lead*z^2 + B.middle*z + B.constTerm := by
  simp only [Data.lead,Data.middle,Data.constTerm,Data.pol,pf,Data.tail_at]
  ring

lemma checked_coefficients (s : Bool) :
    (basic s).lead = (if s then 62 else 80) ∧
    (basic s).middle = (if s then 91 else 33) ∧
    (basic s).constTerm = (if s then 56 else 44) := by cases s <;> decide +kernel

variable {ρ : ResidueMap R F} {s : Bool} {B : Data M}

theorem Fits.coefficients (h : Fits ρ s B) :
    ρ.hom B.lead = (if s then 62 else 80) ∧
    ρ.hom B.middle = (if s then 91 else 33) ∧
    ρ.hom B.constTerm = (if s then 56 else 44) := by
  have ha (i) : ρ.hom (B.A i) = a s i := congrFun h.1 i
  have hd (i) : ρ.hom (B.D i) = d s i := congrFun h.2 i
  simp only [Data.lead,Data.middle,Data.constTerm,pf,map_add,map_sub,map_mul,map_zero,
    map_one,ha,hd]
  exact checked_coefficients s

theorem Fits.leading (h : Fits ρ s B) : IsUnit (pf 0 1 B.D) := by
  apply ρ.lift
  rw [← show B.lead = pf 0 1 B.D from rfl,h.coefficients.1]
  cases s <;> decide +kernel

theorem Fits.absent (h : Fits ρ false B) (c : R) : IsUnit (B.pol c) := by
  apply ρ.lift
  obtain ⟨ha,hb,hc⟩ := h.coefficients
  rw [B.quadratic,map_add,map_add,map_mul,map_pow,map_mul,ha,hb,hc]
  exact (by decide +kernel : ∀ x : F, 80*x^2 + 33*x + 44 ≠ 0) _

end Gross.Layer
