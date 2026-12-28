import Gross.DiscBad
import Gross.DiscLift

/-! A simple rational point for the reduction at parameter zero.
These three affine equations use the nonzero minor in slot (1,4). -/

noncomputable section
namespace Gross.Disc

open Function PadicInt
set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8000

abbrev Three (K : Type) := Fin 3 → K

variable {K T : Type} [CommRing K] [CommRing T]
variable (R : Coeff K) (v z : Three K)

def affine (i : Fin 6) := entry R i 1 (v 0) (v 1) (v 2)

def linear (i : Fin 6) := entry R i 0 (v 0) (v 1) (v 2)

def system : Three K :=
  ![affine R v 0*v 1-affine R v 1+affine R v 3*affine R v 4,
    affine R v 0*v 2-affine R v 2+affine R v 3*affine R v 5,
    affine R v 4*v 2-affine R v 5*v 1+v 0]

def increment (a : K) : Three K :=
  ![linear R z 0*(v 1+a*z 1)+affine R v 0*z 1-linear R z 1+
      linear R z 3*(affine R v 4+a*linear R z 4)+affine R v 3*linear R z 4,
    linear R z 0*(v 2+a*z 2)+affine R v 0*z 2-linear R z 2+
      linear R z 3*(affine R v 5+a*linear R z 5)+affine R v 3*linear R z 5,
    linear R z 4*(v 2+a*z 2)+affine R v 4*z 2-
      (linear R z 5*(v 1+a*z 1)+affine R v 5*z 1)+z 0]

lemma shift (i : Fin 6) (a : K) :
    affine R (v+a • z) i = affine R v i+a*linear R z i := by
  simp [affine,linear,entry]
  ring

theorem increment_spec (a : K) :
    system R (v+a • z) = system R v + a • increment R v z a := by
  funext i
  fin_cases i <;> simp [system,increment,shift] <;> ring

def applyMap (f : K →+* T) : Coeff T := fun i j => f (R i j)

theorem map_system (f : K →+* T) :
    f ∘ system R v = system (applyMap R f) (f ∘ v) := by
  funext i
  fin_cases i <;> simp [system,applyMap,affine,entry]

theorem map_increment (a : K) (f : K →+* T) :
    f ∘ increment R v z a = increment (applyMap R f) (f ∘ v) (f ∘ z) (f a) := by
  funext i
  fin_cases i <;> simp [increment,applyMap,affine,linear,entry]

lemma chart {a b c d e f h i j : K}
    (hb : a*i-b+d*e = 0) (hc : a*j-c+d*f = 0) (hh : e*j-f*i+h = 0) :
    pl a b c d e f 1 h i j := by
  refine ⟨?_,by rwa [mul_one],by rwa [mul_one],?_,by rwa [one_mul]⟩
  · linear_combination a*hh+f*hb-e*hc
  · linear_combination d*hh-j*hb+i*hc

theorem solution [Nontrivial K] (h : system R v = 0) : point R := by
  refine ⟨1,v 0,v 1,v 2,?_,fun he => one_ne_zero he.1⟩
  apply chart
  · exact congrFun h 0
  · exact congrFun h 1
  · exact congrFun h 2

lemma add_direction (y : Three K) :
    increment R v (y+z) 0 = increment R v y 0 + increment R v z 0 := by
  funext i
  fin_cases i <;> simp [increment,linear,entry] <;> ring

lemma scale_direction (a : K) :
    increment R v (a • z) 0 = a • increment R v z 0 := by
  funext i
  fin_cases i <;> simp [increment,linear,entry] <;> ring

variable {p : ℕ} [Fact p.Prime]

theorem differential (A : Coeff ℤ_[p]) (x : Three ℤ_[p]) :
    Differential (system A) x
      (fun y => increment (applyMap A toZMod) (red x) y 0) := by
  intro w hw y a ha
  refine ⟨_,increment_spec A w y a,?_⟩
  change toZMod ∘ increment A w y a = _
  rw [map_increment,ha,show toZMod ∘ w = red x from hw]
  rfl

theorem continuous_system (A : Coeff ℤ_[p]) : Continuous (system A) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [system,affine,entry] <;> fun_prop

end Gross.Disc
