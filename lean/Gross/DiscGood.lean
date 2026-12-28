import Gross.DiscChart

/-! A residue vector and three right inverse columns. -/

noncomputable section
namespace Gross.Disc

open Function PadicInt
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

def seed : Three (ZMod 233) := ![209,125,231]

theorem seed_system : system (good (ZMod 233)) seed = 0 := by
  funext i
  fin_cases i <;> decide +kernel

def deriv (z : Three (ZMod 233)) := increment (good (ZMod 233)) seed z 0

theorem surj_deriv : Surjective deriv := by
  have h0 : deriv ![188,114,123] = ![1,0,0] := by
    funext i
    fin_cases i <;> decide +kernel
  have h1 : deriv ![161,141,178] = ![0,1,0] := by
    funext i
    fin_cases i <;> decide +kernel
  have h2 : deriv ![118,118,21] = ![0,0,1] := by
    funext i
    fin_cases i <;> decide +kernel
  intro w
  refine ⟨w 0 • ![188,114,123] + w 1 • ![161,141,178] + w 2 • ![118,118,21],?_⟩
  unfold deriv at *
  rw [add_direction,add_direction,scale_direction,scale_direction,scale_direction,h0,h1,h2]
  funext i
  fin_cases i <;> simp

theorem disc_solution (A : Coeff ℤ_[233]) (hA : applyMap A toZMod = good (ZMod 233)) :
    ∃ x, system A x = 0 ∧ red x = seed := by
  obtain ⟨z,hz⟩ := red_lift seed
  have he : red (system A z) = 0 := by
    change toZMod ∘ system A z = _
    rw [map_system,hA,show toZMod ∘ z = seed from hz,seed_system]
  have hd := differential A z
  rw [hz,hA] at hd
  rw [← hz]
  exact lift_solution (continuous_system A) hd surj_deriv he

end Gross.Disc
