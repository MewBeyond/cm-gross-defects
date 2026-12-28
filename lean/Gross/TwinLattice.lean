import Gross.TwinEquivalence

/-! Lifting the integer correspondence to any coefficient ring
in which three is invertible. -/

noncomputable section
namespace Gross.Twin

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R : Type*} [CommRing R]

def transfer (A : Tag → Tag → ℤ) : (Tag → R) →ₗ[R] (Tag → R) where
  toFun x i := ∑ j, (A i j:R)*x j
  map_add' x y := by
    funext i
    simp [mul_add,Finset.sum_add_distrib]
  map_smul' c x := by
    funext i
    simp [Finset.mul_sum,mul_left_comm]

lemma transfer_apply (A : Tag → Tag → ℤ) (x : Tag → R) (i : Tag) :
    transfer A x i = ∑ j, (A i j:R)*x j := rfl

lemma composite (A B : Tag → Tag → ℤ)
    (h : ∀ i k, (∑ j, A i j * B j k) = if i = k then 3 else 0)
    (x : Tag → R) :
    transfer A (transfer B x) = (3:R) • x := by
  funext i
  simp only [transfer_apply,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,← Int.cast_mul,← Int.cast_sum,h]
  simp

def intertwiner (u : Rˣ) (hu : (u:R) = 3) : (Tag → R) ≃ₗ[R] (Tag → R) where
  toLinearMap := transfer W
  invFun x := ((u⁻¹:Rˣ):R) • transfer V x
  left_inv x := by
    change ((u⁻¹:Rˣ):R) • transfer V (transfer W x) = _
    rw [composite _ _ inverse_test.2,← hu,smul_smul,Units.inv_mul,one_smul]
  right_inv x := by
    change transfer W (((u⁻¹:Rˣ):R) • transfer V x) = _
    rw [map_smul,composite _ _ inverse_test.1,← hu,smul_smul,Units.inv_mul,one_smul]

theorem equivariant (u : Rˣ) (hu : (u:R) = 3) (g : Auto) (x : Tag → R) :
    intertwiner u hu (x ∘ perm g true) = (intertwiner u hu x) ∘ perm g false := by
  funext i
  change transfer W (x ∘ perm g true) i = transfer W x (perm g false i)
  rw [transfer_apply,transfer_apply]
  refine Fintype.sum_equiv (Equiv.ofBijective _ (perm_bijective g true)) _ _ ?_
  intro j
  change (W i j:R)*x (perm g true j) =
    (W (perm g false i) (perm g true j):R)*x (perm g true j)
  rw [natural]

end Gross.Twin
