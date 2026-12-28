import Gross.MinObstruct
import Gross.MinPerfect

/-! The full level-ring calculation for H plus the second and third weights. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

abbrev Cube (R : Type) := (R × R) × R

abbrev Model (B : Data M) (x y : Vec R) :=
  ((R × R) × Second (value B x y)) × Third B x y

variable (B : Data M) (x y : Vec R)

def forget (e : Second (value B x y) ≃ₗ[R] R) (hs : Subsingleton (Third B x y)) :
    Model B x y ≃ₗ[R] Cube R where
  toFun v := (v.1.1,e v.1.2)
  invFun w := ((w.1,e.symm w.2),0)
  left_inv _ := Prod.ext (Prod.ext rfl (e.symm_apply_apply _)) (hs.elim _ _)
  right_inv _ := Prod.ext rfl (e.apply_symm_apply _)
  map_add' _ _ := Prod.ext rfl (map_add e _ _)
  map_smul' _ _ := Prod.ext rfl (map_smul e _ _)

section
variable {n : ℕ} {D : M4 (Coeff n)} (U : Data D) (a b : Vec (Coeff n)) {s : Bool}

lemma model_of_test (h : test U a b) :
    Nonempty (Model U a b ≃ₗ[Coeff n] Cube (Coeff n)) := by
  obtain ⟨c,d,he⟩ := pf_bezout U _ _ h
  obtain ⟨e⟩ := sec_equiv (w := value U a b) (u := c) (v := d) he
  exact ⟨forget U a b e (third_zero U a b h)⟩

lemma cube_size (n : ℕ) : Nat.card (Cube (Coeff n)) = 101^(3*(n+1)) := by
  rw [Nat.card_prod,Nat.card_prod,Nat.card_zmod,mul_comm 3,pow_mul]
  ring

lemma product_test {r u t : ℕ} (hr : 0 < r) (hu : r ≤ u) (ht : 0 < t) :
    r^3 ≤ r*r*u*t ∧ (r*r*u*t = r^3 → u = r ∧ t = 1) := by
  have e : r^3 = r*r*r := by ring
  rw [e,mul_assoc (r*r)]
  have hh : u ≤ u*t := Nat.le_mul_of_pos_right u ht
  refine ⟨Nat.mul_le_mul_left _ (hu.trans hh),fun h => ?_⟩
  have h' := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos hr hr) h
  have he : u = r := le_antisymm (hh.trans h'.le) hu
  refine ⟨he,?_⟩
  apply Nat.eq_of_mul_eq_mul_left hr
  rw [← he,h',mul_one,he]

theorem bound_model (h : Fits (atPrime n) s U) :
    101^(3*(n+1)) ≤ Nat.card (Model U a b) ∧
    (Nat.card (Model U a b) = 101^(3*(n+1)) ↔ test U a b) := by
  have hl := product_test (Nat.card_pos (α := Coeff n)) (second_size U a b).1
    (Nat.card_pos (α := Third U a b))
  have hs : Nat.card (Model U a b) = Nat.card (Coeff n)*Nat.card (Coeff n)*
      Nat.card (Second (value U a b))*Nat.card (Third U a b) := by
    rw [Nat.card_prod,Nat.card_prod,Nat.card_prod]
  have he : 101^(3*(n+1)) = Nat.card (Coeff n)^3 := by
    rw [Nat.card_zmod,mul_comm 3,pow_mul]
  refine ⟨by rw [hs,he]; exact hl.1,⟨fun hc => ?_,fun ht => ?_⟩⟩
  · rw [hs,he] at hc
    obtain ⟨hu,ht⟩ := hl.2 hc
    cases s with
    | false => exact nonsplit_if U h a b hu
    | true => exact split_if U h a b (Nat.card_eq_one_iff_unique.mp ht).1
  obtain ⟨e⟩ := model_of_test U a b ht
  exact (Nat.card_congr e.toEquiv).trans (cube_size n)

end

end Gross.Minimum
