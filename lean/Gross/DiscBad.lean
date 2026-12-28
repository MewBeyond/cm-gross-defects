import Mathlib.FieldTheory.Finite.Basic
import Gross.Local
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! The two charts in dimension five. The first six minors are functions
of the last four in a basis for the six linear equations. -/

noncomputable section
namespace Gross.Disc

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

abbrev Coeff (K : Type) := Fin 6 → Fin 4 → K
variable {K : Type} [CommRing K]

def entry (R : Coeff K) (s : Fin 6) (g h i j : K) : K :=
  R s 0*g + R s 1*h + R s 2*i + R s 3*j

def pl (a b c d e f g h i j : K) : Prop :=
  a*h-b*f+c*e = 0 ∧ a*i-b*g+d*e = 0 ∧ a*j-c*g+d*f = 0 ∧
  b*j-c*i+d*h = 0 ∧ e*j-f*i+g*h = 0

def meets (R : Coeff K) (g h i j : K) : Prop :=
  pl (entry R 0 g h i j) (entry R 1 g h i j) (entry R 2 g h i j)
    (entry R 3 g h i j) (entry R 4 g h i j) (entry R 5 g h i j) g h i j

def point (R : Coeff K) : Prop :=
  ∃ g h i j, meets R g h i j ∧ ¬ (g = 0 ∧ h = 0 ∧ i = 0 ∧ j = 0)

def bad (K : Type) [CommRing K] : Coeff K :=
  ![![61,80,200,199],
    ![177,187,211,91],
    ![61,164,170,183],
    ![65,140,230,19],
    ![136,45,85,117],
    ![21,221,138,98]]

def good (K : Type) [CommRing K] : Coeff K :=
  ![![83,217,221,107],
    ![182,12,176,148],
    ![203,148,6,167],
    ![3,64,227,222],
    ![205,212,74,33],
    ![44,219,5,167]]


/-- The Pluecker equations hold on the minor vector of two columns. -/
theorem minors (u v : Fin 5 → K) :
    let f := fun i j => u i*v j-u j*v i
    pl (f 0 1) (f 0 2) (f 0 3) (f 0 4) (f 1 2)
      (f 1 3) (f 1 4) (f 2 3) (f 2 4) (f 3 4) := by
  dsimp [pl]
  refine ⟨?_,?_,?_,?_,?_⟩ <;> ring

lemma first {g h i j : K} (hc : (233:K) = 0) (q : meets (bad K) g h i j) :
    let v := 87*g^2-101*g*h-86*g*i+11*g*j-96*h^2
    let w := 78*g^2+110*g*h-97*g*i-100*g*j+19*h^2
    h^3-g*v = 0 ∧ h*v-g*w = 0 ∧
    h*w+g*(34*g^2+183*g*h+35*h^2+12*v+117*w) = 0 := by
  have eq := q
  simp [meets,bad,entry,pl] at eq
  obtain ⟨q0,q1,q2,q3,q4⟩ := eq
  dsimp only
  refine ⟨?_,?_,?_⟩
  · linear_combination (-31*g-81*h-30*i) * q0 +
      (-84*g-92*h-31*i) * q1 +
      (-114*g-90*h-5*i) * q2 +
      (37*g-88*h-14*i) * q3 +
      (9*g-105*h) * q4 +
      (4370*g^3+19358*g^2*h+21591*g^2*i+8558*g^2*j+21892*g*h^2+56106*g*h*i+24668*g*h*j+25825*g*i^2+26195*g*i*j+3453*g*j^2+2718*h^3+15382*h^2*i+10096*h^2*j+12792*h*i^2+23210*h*i*j+6104*h*j^2+1410*i^3+4652*i^2*j+1954*i*j^2) * hc
  · linear_combination (-41*g+87*h+84*i) * q0 +
      (-96*g-22*h-53*i) * q1 +
      (-34*g+19*h+14*i) * q2 +
      (-84*g+60*h-54*i) * q3 +
      (-90*g+61*h) * q4 +
      (4565*g^3+7344*g^2*h+17206*g^2*i+7494*g^2*j+8539*g*h^2+23444*g*h*i+3479*g*h*j+17777*g*i^2+13265*g*i*j+3493*g*j^2+10681*h^3+27156*h^2*i+4133*h^2*j+23972*h*i^2+6601*h*i*j-4677*h*j^2+7834*i^3+4220*i^2*j-4101*i*j^2) * hc
  · linear_combination (-77*g+92*h-104*i) * q0 +
      (93*g+116*h+110*i) * q1 +
      (-18*g-79*h-95*i) * q2 +
      (79*g-41*h-33*i) * q3 +
      (75*g+102*h) * q4 +
      (-1800*g^3-18945*g^2*h-15300*g^2*i+549*g^2*j-9297*g*h^2-44882*g*h*i-16991*g*h*j-22179*g*i^2-5114*g*i*j+3332*g*j^2+20751*h^3+27318*h^2*i+1809*h^2*j+2214*h*i^2-12159*h*i*j-5376*h*j^2-2954*i^3-2230*i^2*j+5380*i*j^2) * hc

lemma zero {i j : K} (hc : (233:K) = 0) (q : meets (bad K) 0 0 i j) :
    i^2 = 0 ∧ j^2 = 0 := by
  simp [meets,bad,entry,pl] at q
  obtain ⟨q0,q1,q2,_,_⟩ := q
  constructor
  · linear_combination (45) * q0 +
      (49) * q1 +
      (2) * q2 +
      (-1593*i^2-6685*i*j-2898*j^2) * hc
  · linear_combination (95) * q0 +
      (59) * q1 +
      (114) * q2 +
      (-14550*i^2-20583*i*j-6665*j^2) * hc

theorem eliminate {F : Type} [Field F] (hc : (233:F) = 0) (h0 : point (bad F)) :
    ∃ t : F, t^5 + 117*t^4 + 12*t^3 + 35*t^2 + 183*t + 34 = 0 := by
  obtain ⟨g,h,i,j,hq,hn⟩ := h0
  obtain ⟨a,b,c⟩ := first hc hq
  have hg : g ≠ 0 := by
    rintro rfl
    rw [zero_mul,sub_zero] at a
    obtain rfl : h = 0 := pow_eq_zero a
    obtain ⟨hi,hj⟩ := zero hc hq
    exact hn ⟨rfl,rfl,pow_eq_zero hi,pow_eq_zero hj⟩
  have he : h^5+117*g*h^4+12*g^2*h^3+35*g^3*h^2+183*g^4*h+34*g^5 = 0 := by
    linear_combination (h^2+117*g*h+12*g^2)*a + g*(h+117*g)*b + g^2*c
  refine ⟨h/g,?_⟩
  field_simp
  linear_combination he

/-- Successive binary powers modulo the quintic and a final Bezout identity. -/
theorem quintic {F : Type} [Field F] (hc : (233:F) = 0) (t : F) (hf : t^233 = t)
    (h : t^5 + 117*t^4 + 12*t^3 + 35*t^2 + 183*t + 34 = 0) : False := by
  have h7 : t^7 = 6*t^4+92*t^3+61*t^2+12*t+50 := by
    linear_combination (t^2+116*t-70)*h + (-t^6-58*t^5+29*t^4-15*t^3-81*t^2+38*t+10)*hc
  have h14 : t^14 = 14*t^4-14*t^3-76*t^2-7*t+52 := by
    change t^(7*2+0) = _
    rw [pow_add,pow_mul,h7]
    linear_combination (36*t^3-79*t^2+66*t+72)*h + (-13*t^7+77*t^6+14*t^5-28*t^4+89*t^3-24*t^2-61*t)*hc
  have h29 : t^29 = -52*t^4-9*t^3+40*t^2-52*t+44 := by
    change t^(14*2+1) = _
    rw [pow_add,pow_mul,h14]
    linear_combination (-37*t^4-24*t^3-78*t^2+59*t-15)*h + (t^9+17*t^8+6*t^7+54*t^6+39*t^5+39*t^4+23*t^3-36*t^2+15*t+2)*hc
  have h58 : t^58 = -94*t^4-20*t^3-105*t^2+60*t+5 := by
    change t^(29*2+0) = _
    rw [pow_add,pow_mul,h29]
    linear_combination (-92*t^3+50*t^2+29*t-46)*h + (12*t^8+50*t^7-38*t^6+17*t^5+78*t^4-49*t^3+4*t^2+12*t+15)*hc
  have h116 : t^116 = 112*t^4+114*t^3-73*t^2+10*t+72 := by
    change t^(58*2+0) = _
    rw [pow_add,pow_mul,h58]
    linear_combination (-18*t^3+41*t^2-52*t+74)*h + (38*t^8+25*t^7+67*t^6-4*t^5+6*t^4-81*t^3+35*t^2-48*t-11)*hc
  have h233 : t^233 = -33*t^4+87*t^3-19*t^2-31*t-15 := by
    change t^(116*2+1) = _
    rw [pow_add,pow_mul,h116]
    linear_combination (-38*t^4-75*t^3+50*t^2-83*t+21)*h + (54*t^9+129*t^8+25*t^7-77*t^6+182*t^5+115*t^4-62*t^3+61*t^2+18*t-3)*hc
  rw [hf] at h233
  have ho : (1:F) = 0 := by
    linear_combination (103*t^3-111*t^2+76*t+70)*h + (11*t^4+112*t^3+92*t^2+67*t-112)*h233 +
      (-2*t^8-63*t^7+78*t^6-34*t^5-86*t^4-10*t^3-60*t^2-55*t-3)*hc
  exact one_ne_zero ho

instance prime233 : Fact (Nat.Prime 233) := ⟨by decide⟩

theorem obstruction : ¬ point (bad (ZMod 233)) := by
  intro h
  have hc : (233:ZMod 233) = 0 := by decide +kernel
  obtain ⟨t,ht⟩ := eliminate hc h
  exact quintic hc t (ZMod.pow_card t) ht

end Gross.Disc
