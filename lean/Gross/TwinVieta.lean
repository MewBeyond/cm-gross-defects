import Gross.TwinEmbedding

/-! The three omitted roots and the polynomial with the eight
signed sums as roots. These computations are in characteristic zero. -/

noncomputable section
namespace Gross.Twin

set_option autoImplicit false
set_option maxHeartbeats 1800000

section
variable {E : Type} [Field E]

def s₁ (u : E) := 21-u
def s₂ (u : E) := 150-u*s₁ u
def s₃ (u : E) := 417-u*s₂ u

lemma vieta (u v w z : E)
    (hu : quart u = 0) (hv : quart v = 0) (hw : quart w = 0) (hz : quart z = 0)
    (uv : u ≠ v) (uw : u ≠ w) (uz : u ≠ z)
    (vw : v ≠ w) (vz : v ≠ z) (wz : w ≠ z) :
    v+w+z = s₁ u ∧ v*w+v*z+w*z = s₂ u ∧ v*w*z = s₃ u := by
  let q (x : E) := x^3 - s₁ u*x^2 + s₂ u*x - s₃ u
  have vanish (a : E) (ha : quart a = 0) (hne : u ≠ a) : q a = 0 := by
    apply (mul_eq_zero.mp (show (a-u)*q a = 0 by
      unfold q s₃ s₂ s₁
      unfold quart at hu ha
      linear_combination ha - hu)).resolve_left (sub_ne_zero.mpr hne.symm)
  have pair (a : E) (ha : quart a = 0) (h1 : u ≠ a) (h2 : v ≠ a) :
      v^2+v*a+a^2 - s₁ u*(v+a) + s₂ u = 0 := by
    have h := vanish v hv uv
    have e := vanish a ha h1
    unfold q at h e
    apply (mul_eq_zero.mp (show (v-a)*(v^2+v*a+a^2 - s₁ u*(v+a) + s₂ u) = 0 by
      linear_combination h - e)).resolve_left (sub_ne_zero.mpr h2)
  have c := pair w hw uw vw
  have d := pair z hz uz vz
  have a : v+w+z = s₁ u := by
    apply sub_eq_zero.mp
    exact (mul_eq_zero.mp (show (w-z)*(v+w+z-s₁ u) = 0 by
      linear_combination c - d)).resolve_left (sub_ne_zero.mpr wz)
  have b : v*w+v*z+w*z = s₂ u := by
    rw [← a] at c
    linear_combination -c
  refine ⟨a,b,?_⟩
  have h := vanish v hv uv
  unfold q at h
  rw [← a,← b] at h
  linear_combination h

lemma sum_identity (u : E) (hu : quart u = 0) :
    ((rad true u-s₁ u)^2 - 4*s₂ u)^2 - 64*s₃ u*rad true u = 0 := by
  simp only [rad,if_true,s₃,s₂,s₁]
  unfold quart at hu
  linear_combination (16*u^8 - 816*u^7 + 17968*u^6 - 222432*u^5 + 1686768*u^4 - 7986432*u^3 + 22928256*u^2 - 36270864*u + 24099264)*hu

def epsilon (b : Bool) : ℤ := if b then 1 else -1

def three (a b c : Bool) (x y z : E) : E :=
  (epsilon a:E)*x + (epsilon b:E)*y + (epsilon c:E)*z

lemma some_sum (x y z r : E)
    (h : (((-r^2 - (-x^2 + -y^2 + -z^2))^2 -
        4*((-x^2)*(-y^2)+(-x^2)*(-z^2)+(-y^2)*(-z^2)))^2 -
        64*((-x^2)*(-y^2)*(-z^2))*(-r^2)) = 0) :
    ∃ a b c, r = three a b c x y z := by
  by_contra! hn
  have nonzero (a b c : Bool) : r - three a b c x y z ≠ 0 := sub_ne_zero.mpr (hn a b c)
  have ne (a b : Bool) := mul_ne_zero (nonzero a b false) (nonzero a b true)
  have bad := mul_ne_zero (mul_ne_zero (ne false false) (ne false true))
    (mul_ne_zero (ne true false) (ne true true))
  apply bad
  simp only [three,epsilon,if_true,Bool.false_eq_true,if_false,Int.cast_one,Int.cast_neg]
  linear_combination h

end

def j₁ (i : Four) : Four := (i.1,!i.2)
def j₂ (i : Four) : Four := (!i.1,i.2)
def j₃ (i : Four) : Four := (!i.1,!i.2)

lemma t_injective : Function.Injective tq := by
  intro i j e
  have h := congrArg PadicInt.toZMod (show t i = t j from Subtype.ext e)
  rw [reduce_t,reduce_t] at h
  exact (show ∀ a b : Four, (t₀ a : ZMod 101) = t₀ b → a = b by decide +kernel) i j h

def localY (s : Bool) (i : Four) : Qp := y s i

lemma local_square (s : Bool) (i : Four) : localY s i ^ 2 = -rad s (tq i) :=
  root_relation s (i,true)

lemma local_t (i : Four) : tq i = -(localY false i)^2 := by
  rw [local_square]
  simp [rad]

lemma omitted (i : Four) :
    ∃ a b c, localY true i =
      three a b c (localY false (j₁ i)) (localY false (j₂ i)) (localY false (j₃ i)) := by
  have distinct : ∀ i : Four, i ≠ j₁ i ∧ i ≠ j₂ i ∧ i ≠ j₃ i ∧
      j₁ i ≠ j₂ i ∧ j₁ i ≠ j₃ i ∧ j₂ i ≠ j₃ i := by decide +kernel
  obtain ⟨a,b,c,d,e,f⟩ := distinct i
  obtain ⟨u,v,w⟩ := vieta _ _ _ _ (t_relation i) (t_relation (j₁ i))
    (t_relation (j₂ i)) (t_relation (j₃ i))
    (t_injective.ne a) (t_injective.ne b) (t_injective.ne c)
    (t_injective.ne d) (t_injective.ne e) (t_injective.ne f)
  apply some_sum
  rw [local_square true,neg_neg,← local_t,← local_t,← local_t,u,v,w]
  exact sum_identity _ (t_relation i)

end Gross.Twin
