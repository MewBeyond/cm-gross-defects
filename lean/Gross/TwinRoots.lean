import Gross.TwinData

/-! Lifting the common quartic, then the two quadratics. A label of the
second quadratic root on its own is not a label of an embedding. -/

noncomputable section
namespace Gross.Twin

open Polynomial PadicInt OcticData Residue
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000

section
variable {E : Type} [CommRing E]

def quart (t : E) := t^4-21*t^3+150*t^2-417*t+388
def slope (t : E) := 4*t^3-63*t^2+300*t-417
def secant (x y : E) :=
  (x+y)*(x^2+y^2)-21*(x^2+x*y+y^2)+150*(x+y)-417

def rad (s : Bool) (t : E) := if s then 333-201*t+36*t^2-2*t^3 else t

lemma subtract (x y : E) : quart x - quart y = secant x y * (x-y) := by
  unfold quart secant
  ring

lemma along (x : E) : secant x x = slope x := by
  unfold secant slope
  ring

end

lemma reduceQ (x : Zp) : toZMod (quart x) = quart (toZMod x) := by
  simp [quart,map_ofNat]

lemma reduceD (s : Bool) (x : Zp) : toZMod (rad s x) = rad s (toZMod x) := by
  cases s <;> simp [rad,map_ofNat]

def near (m : ℤ) := m = (101:ℤ)^26 * (m / (101:ℤ)^26)

lemma enough {m : ℤ} (h : near m) : (101:Zp)^26 ∣ (m:Zp) := by
  refine ⟨(m / (101:ℤ)^26:ℤ),?_⟩
  unfold near at h
  exact_mod_cast h

theorem quart_test : ∀ i, quart (t₀ i : ZMod 101) = 0 ∧
    slope (t₀ i : ZMod 101) ≠ 0 ∧ near (quart (t₀ i)) := by
  unfold near
  decide +kernel

theorem pair_test : ∀ s i, (y₀ s i : ZMod 101)^2 = -rad s (t₀ i : ZMod 101) ∧
    2*(y₀ s i : ZMod 101) ≠ 0 ∧ near ((y₀ s i)^2+rad s (t₀ i)) := by
  unfold near
  decide +kernel

lemma lift_quart (i : Four) :
    ∃ x : Zp, quart x = 0 ∧ toZMod x = t₀ i := by
  let f : Polynomial Zp := X^4-C 21*X^3+C 150*X^2-C 417*X+C 388
  have he (x : Zp) : f.aeval x = quart x := by simp [f,quart]
  have hd (x : Zp) : f.derivative.aeval x = slope x := by
    simp [f,slope,derivative_pow]
    ring
  have hn : ‖f.derivative.aeval (t₀ i : Zp)‖ = 1 := by
    rw [hd]
    apply LocalSquare.residue_unit
    rw [show toZMod (slope (t₀ i : Zp)) = slope (t₀ i : ZMod 101) by simp [slope,map_ofNat]]
    exact (quart_test i).2.1
  have hh : ‖f.aeval (t₀ i : Zp)‖ < ‖f.derivative.aeval (t₀ i : Zp)‖^2 := by
    rw [hn,one_pow,he,← LocalSquare.residue_zero,reduceQ,map_intCast]
    exact (quart_test i).1
  obtain ⟨x,hx,hxa,_⟩ := hensels_lemma hh
  rw [he] at hx
  rw [hn,← LocalSquare.residue_zero,map_sub,map_intCast,sub_eq_zero] at hxa
  exact ⟨x,hx,hxa⟩

def t (i : Four) : Zp := (lift_quart i).choose

lemma quart_zero (i : Four) : quart (t i) = 0 := (lift_quart i).choose_spec.1
lemma reduce_t (i : Four) : toZMod (t i) = t₀ i := (lift_quart i).choose_spec.2

lemma t_precision (i : Four) : Approx (t i) (t₀ i) 24 := by
  have hu : IsUnit (secant (t i) (t₀ i:Zp)) := by
    apply PadicInt.isUnit_iff.mpr
    apply LocalSquare.residue_unit
    rw [show toZMod (secant (t i) (t₀ i:Zp)) =
        secant (t₀ i : ZMod 101) (t₀ i : ZMod 101) by simp [secant,map_ofNat,reduce_t],along]
    exact (quart_test i).2.1
  have hd : (101:Zp)^26 ∣ quart (t₀ i : Zp) := by
    have e := enough (quart_test i).2.2
    unfold quart at *
    push_cast at e
    exact e
  have hv : (101:Zp)^26 ∣ t i-(t₀ i : Zp) := by
    rw [← hu.dvd_mul_left,← subtract,quart_zero,zero_sub]
    exact dvd_neg.mpr hd
  obtain ⟨w,hw⟩ := hv
  exact ⟨w,sub_eq_iff_eq_add'.mp hw⟩

lemma lift_pair (s : Bool) (i : Four) :
    ∃ x : Zp, x^2 = -rad s (t i) ∧ toZMod x = y₀ s i := by
  have h₁ : (toZMod (y₀ s i : Zp))^2 = toZMod (-rad s (t i)) := by
    rw [map_intCast,map_neg,reduceD,reduce_t]
    exact (pair_test s i).1
  have h₂ : 2*toZMod (y₀ s i : Zp) ≠ 0 := by
    rw [map_intCast]
    exact (pair_test s i).2.1
  obtain ⟨x,hx,hz⟩ := LocalSquare.sufficient _ _ h₁ h₂
  exact ⟨x,hx,hz.trans (map_intCast _ _)⟩

def y (s : Bool) (i : Four) : Zp := (lift_pair s i).choose

lemma y_square (s : Bool) (i : Four) : (y s i)^2 = -rad s (t i) :=
  (lift_pair s i).choose_spec.1
lemma reduce_y (s : Bool) (i : Four) : toZMod (y s i) = y₀ s i :=
  (lift_pair s i).choose_spec.2

lemma rad_precision (s : Bool) (i : Four) :
    Approx (rad s (t i)) (rad s (t₀ i)) 24 := by
  have h := (t_precision i).eval (radList s)
  have he (x : Zp) : value (radList s) x = rad s x := by
    cases s <;> simp [radList,value,rad]
    ring
  have hi (x : ℤ) : poly (radList s) x = rad s x := by
    cases s <;> simp [radList,poly,rad]
    ring
  rwa [he,hi] at h

lemma y_precision (s : Bool) (i : Four) : Approx (y s i) (y₀ s i) 24 := by
  have hu : IsUnit (y s i + (y₀ s i:Zp)) := by
    apply PadicInt.isUnit_iff.mpr
    apply LocalSquare.residue_unit
    rw [map_add,reduce_y,map_intCast,← two_mul]
    exact (pair_test s i).2.1
  have hd : (101:Zp)^26 ∣ (y₀ s i:Zp)^2 + rad s (t i) := by
    obtain ⟨w,hw⟩ := rad_precision s i
    rw [hw,← add_assoc]
    refine dvd_add ?_ (dvd_mul_right _ w)
    simpa only [Int.cast_add,Int.cast_pow] using enough (pair_test s i).2.2
  have hv : (101:Zp)^26 ∣ y s i-(y₀ s i : Zp) := by
    rw [← hu.dvd_mul_left,← sq_sub_sq,y_square]
    simpa only [neg_sub_left,add_comm] using dvd_neg.mpr hd
  obtain ⟨w,hw⟩ := hv
  exact ⟨w,sub_eq_iff_eq_add'.mp hw⟩

end Gross.Twin
