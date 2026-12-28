import Gross.PlacePencil

/-! The two linear systems on a prescribed support. The units at the other places are zero. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I E : Type} [Field K] [AddCommGroup E] [Module K E]
variable (T : Set I) (R B : (I → E) →ₗ[K] (I → K))

def weights (x : I → E) : (I → K) →ₗ[K] (I → E) where
  toFun c i := c i • x i
  map_add' c b := funext fun i => add_smul (c i) (b i) (x i)
  map_smul' a c := funext fun i => mul_smul a (c i) (x i)

def cutTo (S : Set I) : (I → K) →ₗ[K] (S → K) :=
  LinearMap.pi fun i => LinearMap.proj i.val

def test (x : I → E) : (I → K) →ₗ[K] (T → K) :=
  LinearMap.pi fun i => (LinearMap.proj i.val).comp (B.comp (weights x)) -
                        R x i.val • LinearMap.proj i.val

lemma value (x : I → E) (c : I → K) (i : T) :
    test T R B x c i = B (weights x c) i.val - c i.val*R x i.val :=
  congrArg (B (weights x c) i.val - ·) (mul_comm _ _)

lemma zeros (x : I → E) (c : I → K) :
    test T R B x c = 0 ↔ ∀ i ∈ T, B (weights x c) i = c i*R x i := by
  constructor
  · intro h i hi
    exact sub_eq_zero.mp ((value T R B _ _ ⟨i,hi⟩).symm.trans (congrFun h ⟨i,hi⟩))
  · intro h
    funext i
    rw [value,h _ i.property,sub_self]
    rfl

lemma pencil_test (x w : I → E) (t : K) :
    test T R B (x+t • w) = test T R B x + t • test T R B w := by
  ext c i
  have hc : weights (x+t • w) c = weights x c + t • weights w c := by
    funext j
    change c j • (x j+t • w j) = c j • x j + t • (c j • w j)
    rw [smul_add,smul_comm (c j) t]
  simp only [LinearMap.add_apply,LinearMap.smul_apply,Pi.add_apply,Pi.smul_apply,
    value,hc,map_add,map_smul,smul_eq_mul]
  ring

lemma const_member (x : I → E) :
    (fun _ : I => (1:K)) ∈ LinearMap.ker (test T R R x) := by
  rw [LinearMap.mem_ker,zeros]
  have hw : weights x (fun _ => (1:K)) = x := funext fun _ => one_smul K _
  intro i _
  rw [hw,one_mul]

lemma specialize (p : I) {w : I → E} (hs : ∀ i ≠ p, w i = 0) (c : I → K) :
    weights w c = c p • w := by
  funext i
  change c i • w i = c p • w i
  by_cases hi : i = p
  · rw [hi]
  · simp only [hs i hi,smul_zero]

def free (T : Set I) (p : I) := {i | i ∉ T ∨ i = p}

lemma star_minus {p : I} {w : I → E} (hs : ∀ i ≠ p, w i = 0)
    (hn : ∀ i ∈ T, R w i ≠ 0) (c : I → K) (h : test T R R w c = 0)
    (hc : cutTo (free T p) c = 0) : c = 0 := by
  have hp : c p = 0 := congrFun hc ⟨p,Or.inr rfl⟩
  funext i
  by_cases hi : i ∈ T
  · have he := (zeros T R R w c).mp h i hi
    rw [specialize p hs,hp,zero_smul,map_zero,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (hn i hi)
  · exact congrFun hc ⟨i,Or.inl hi⟩

lemma star_plus {p : I} {w : I → E} (hs : ∀ i ≠ p, w i = 0)
    (hn : ∀ i ∈ T, R w i ≠ 0) (hb : p ∈ T → B w p ≠ R w p)
    (c : I → K) (h : test T R B w c = 0) (hc : cutTo (Tᶜ) c = 0) : c = 0 := by
  have hp : c p = 0 := by
    by_cases hq : p ∈ T
    · have he := (zeros T R B w c).mp h p hq
      rw [specialize p hs,map_smul,Pi.smul_apply,smul_eq_mul] at he
      exact (mul_eq_zero.mp (show c p * (B w p - R w p) = 0 by
        rw [mul_sub,he,sub_self])).resolve_right (sub_ne_zero.mpr (hb hq))
    · exact congrFun hc ⟨p,hq⟩
  funext i
  by_cases hi : i ∈ T
  · have he := (zeros T R B w c).mp h i hi
    rw [specialize p hs,hp,zero_smul,map_zero,Pi.zero_apply] at he
    exact (mul_eq_zero.mp he.symm).resolve_right (hn i hi)
  · exact congrFun hc ⟨i,hi⟩

end Gross.Places
