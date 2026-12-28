import Gross.NormMinimum
import Gross.NormSimple

/-! Restrictions of the pencil to an ordered pair in the minus summand. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

variable (B : Data M)

def pair (X Y : R) (x y : Vec R) :=
  Norm.applyForm (Norm.pencil B X Y) (0,x) (0,y)

lemma formula (X Y : R) (x y : Vec R) :
    pair B X Y x y = Norm.dot x (Norm.cross X Y (B.tail X Y) y) := by
  simp only [pair,Norm.applyForm,Norm.pencil,zero_mul,sub_zero,zero_add]

lemma linear (X Y : R) (x y : Vec R) :
    pair B X Y x y = X*pair B 1 0 x y + Y*pair B 0 1 x y := by
  have h : Norm.pencil B X Y = X • Norm.pencil B 1 0 + Y • Norm.pencil B 0 1 := by
    change Norm.coordinate B (X,Y) = X • Norm.coordinate B (1,0) + Y • Norm.coordinate B (0,1)
    rw [← map_smul,← map_smul,← map_add]
    simp
  unfold pair
  rw [h,Norm.form_add,Norm.form_mul,Norm.form_mul]

lemma alternating (X Y : R) (x : Vec R) : pair B X Y x x = 0 := Norm.form_alt _ _

lemma skew (X Y : R) (x y : Vec R) : pair B X Y x y = -pair B X Y y x :=
  Norm.form_skew _ _ _

lemma right (X Y : R) (x y z : Vec R) (c : R) :
    pair B X Y x (c • y + z) = c * pair B X Y x y + pair B X Y x z := by
  have h := Norm.form_right (Norm.pencil B X Y) (0,x) (0,y) (0,z) c
  simpa only [pair,Prod.smul_mk,Prod.mk_add_mk,smul_zero,zero_add] using h

def eval (X Y : R) (x : Vec R) : Vec R →ₗ[R] R where
  toFun y := pair B X Y x y
  map_add' y z := by simpa only [one_smul,one_mul] using right B X Y x y z 1
  map_smul' c y := by
    have h : pair B X Y x 0 = 0 := Norm.at_zero (Norm.table_laws _) _
    simpa only [h,add_zero,RingHom.id_apply,smul_eq_mul] using right B X Y x y 0 c

lemma left (X Y : R) (x y z : Vec R) (c : R) :
    pair B X Y (c • y + z) x = c * pair B X Y y x + pair B X Y z x := by
  rw [skew,right,skew B X Y x y,skew B X Y x z]
  ring

lemma left_smul (X Y : R) (x y : Vec R) (c : R) :
    pair B X Y (c • x) y = c * pair B X Y x y := by
  rw [skew,skew B X Y x y,mul_neg]
  exact congrArg Neg.neg (map_smul (eval B X Y y) c x)

def detect (x : Vec R) : Vec R →ₗ[R] (R × R) :=
  (eval B 1 0 x).prod (eval B 0 1 x)

lemma inject (X Y : R) (x : Vec R) (h : IsUnit (pf X Y (B.tail X Y)))
    (hz : ∀ y, pair B X Y x y = 0) : x = 0 := by
  apply (Norm.cross_regular _ _ _ _ h).mp
  funext i
  have he := hz (Norm.single i)
  rw [skew,formula,Norm.dot_single,neg_eq_zero] at he
  exact he

def test (x y : Vec R) : Prop :=
  let a := pair B 1 0 x y
  let b := pair B 0 1 x y
  IsUnit (pf (-b) a (B.tail (-b) a))

def mix (x y : Vec R) (v : R × R) : Vec R := v.1 • x + v.2 • y

def area (v w : R × R) := v.1*w.2 - v.2*w.1

lemma restriction (X Y : R) (x y : Vec R) (v w : R × R) :
    pair B X Y (mix x y v) (mix x y w) = area v w * pair B X Y x y := by
  rw [mix,mix,left,left_smul,right,right]
  have h (u t : Vec R) (c : R) : pair B X Y u (c • t) = c * pair B X Y u t :=
    map_smul (eval B X Y u) c t
  simp only [h,alternating,skew B X Y y x,area]
  ring

lemma pf_scale (X Y c : R) :
    pf (c*X) (c*Y) (B.tail (c*X) (c*Y)) = c^2 * pf X Y (B.tail X Y) := by
  simp only [pf,Data.tail_at]
  ring

lemma basis_test (x y : Vec R) (v w : R × R) :
    test B (mix x y v) (mix x y w) ↔ IsUnit (area v w) ∧ test B x y := by
  unfold test
  simp only [restriction,← mul_neg,pf_scale,IsUnit.mul_iff,isUnit_pow_iff (by decide : 2 ≠ 0)]

end Gross.Triple
