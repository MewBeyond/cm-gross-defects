import Gross.LayerTower
import Gross.LayerMaximal

/-! Two simple roots in the local integer ring. The unit divided
difference proves uniqueness in every residue ring. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin
open PadicInt Polynomial
set_option maxRecDepth 18000
set_option maxHeartbeats 2600000

def label (b : Bool) : ℕ := if b then 71 else 66

lemma tests (b : Bool) :
    let z : F := (label b : ℕ)
    62*z^2 + 91*z + 56 = 0 ∧ 62*(z+z) + 91 ≠ 0 ∧
    z ≠ 0 ∧ 56 + z*90 ≠ 0 := by cases b <;> decide +kernel

variable {R : Type} [CommRing R] {M : M4 R} {B : Data M} {ρ : ResidueMap R F}

lemma Fits.root_label (h : Fits ρ true B) {z : R} (hz : B.pol z = 0) :
    ∃ b, ρ.hom z = label b := by
  obtain ⟨ha,hb,hc⟩ := h.coefficients
  have h₁ : 62*(ρ.hom z)^2+91*(ρ.hom z)+56 = 0 := by
    have e := congrArg ρ.hom hz
    rw [B.quadratic,map_add,map_add,map_mul,map_pow,map_mul,ha,hb,hc,map_zero] at e
    exact e
  exact (by decide +kernel : ∀ t : F, 62*t^2+91*t+56 = 0 →
    ∃ b, t = label b) _ h₁

lemma Fits.deriv (h : Fits ρ true B) (b : Bool) (z w : R)
    (hz : ρ.hom z = label b) (hw : ρ.hom w = label b) :
    ρ.hom (B.lead*(z+w)+B.middle) ≠ 0 := by
  rw [map_add,map_mul,map_add,h.coefficients.1,h.coefficients.2.1,hz,hw]
  exact (tests b).2.1

lemma Fits.root_units (h : Fits ρ true B) : B.RootUnits := by
  intro z hz
  obtain ⟨b,hb⟩ := h.root_label hz
  refine ⟨ρ.lift (by rw [hb];exact (tests b).2.2.1),ρ.lift ?_⟩
  have ha : ρ.hom (B.A i₀) = 56 := congrFun h.1 i₀
  have hd : ρ.hom (B.D i₀) = 90 := congrFun h.2 i₀
  rw [Data.tail_at,one_mul,map_add,map_mul,ha,hd,hb]
  exact (tests b).2.2.2

lemma Fits.unique (h : Fits ρ true B) (b : Bool) {z w : R}
    (hz : B.pol z = 0) (hw : B.pol w = 0)
    (h₁ : ρ.hom z = label b) (h₂ : ρ.hom w = label b) : z = w := by
  apply uncancel (ρ.lift (h.deriv b z w h₁ h₂))
  rw [B.quadratic] at hz hw
  linear_combination hz - hw

theorem lift_roots {N : M4 Twin.Zp} (D : Data N) (h : Fits red true D) (b : Bool) :
    ∃ z, D.pol z = 0 ∧ red.hom z = label b := by
  let f : Polynomial Twin.Zp := C D.lead*X^2+C D.middle*X+C D.constTerm
  let l : Twin.Zp := label b
  have he (x : Twin.Zp) : f.aeval x = D.pol x := by simp [f,D.quadratic]
  have hd (x : Twin.Zp) : f.derivative.aeval x = D.lead*(x+x)+D.middle := by
    simp [f,derivative_pow,two_mul]
  have hl : red.hom l = label b := map_natCast _ _
  have hn : ‖f.derivative.aeval l‖ = 1 := by
    rw [hd]
    exact LocalSquare.residue_unit (h.deriv b l l hl hl)
  have hh : ‖f.aeval l‖ < ‖f.derivative.aeval l‖^2 := by
    rw [hn,one_pow,he,← LocalSquare.residue_zero]
    change red.hom (D.pol l) = 0
    obtain ⟨ha,hb,hc⟩ := h.coefficients
    rw [D.quadratic,map_add,map_add,map_mul,map_pow,map_mul,ha,hb,hc,hl]
    exact (tests b).1
  obtain ⟨z,hz,hz',_⟩ := hensels_lemma hh
  rw [he] at hz
  rw [hn,← LocalSquare.residue_zero,map_sub,sub_eq_zero] at hz'
  exact ⟨z,hz,hz'.trans hl⟩

end Gross.Layer
