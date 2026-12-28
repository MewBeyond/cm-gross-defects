import Gross.LayerTower

/-! Counting lifts with a prescribed set of allowed residues.
A set-theoretic section suffices, so no averaging is needed. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

abbrev ZeroDigits (n : ℕ) := {x : Coeff n // reduce n x = 0}

def sectionAt (n : ℕ) (i : F) : Coeff n := i.val

lemma section_eq (n : ℕ) (i : F) : reduce n (sectionAt n i) = i := by
  rw [sectionAt,map_natCast,ZMod.natCast_zmod_val]

def high (n : ℕ) (x : Coeff n) : ZeroDigits n :=
  ⟨x-sectionAt n (reduce n x),by rw [map_sub,section_eq,sub_self]⟩

def join (n : ℕ) (i : F) (x : ZeroDigits n) : Coeff n := x.val + sectionAt n i

lemma join_mod (n : ℕ) (i : F) (x : ZeroDigits n) : reduce n (join n i x) = i := by
  rw [join,map_add,x.property,section_eq,zero_add]

lemma high_join (n : ℕ) (i : F) (x : ZeroDigits n) : high n (join n i x) = x := by
  apply Subtype.ext
  change join n i x - sectionAt n (reduce n (join n i x)) = x.val
  rw [join_mod,join,add_sub_cancel_right]

def digits (n : ℕ) : Coeff n ≃ F × ZeroDigits n where
  toFun x := (reduce n x,high n x)
  invFun y := join n y.1 y.2
  left_inv _ := sub_add_cancel _ _
  right_inv _ := Prod.ext (join_mod _ _ _) (high_join _ _ _)

def selected (n : ℕ) (P : F → Prop) :
    {t : Coeff n // P (reduce n t)} ≃ {s : F // P s} × ZeroDigits n where
  toFun x := (⟨reduce n x.val,x.property⟩,high n x.val)
  invFun y := ⟨join n y.1.val y.2,by rw [join_mod];exact y.1.property⟩
  left_inv x := Subtype.ext (sub_add_cancel _ _)
  right_inv y := Prod.ext (Subtype.ext (join_mod _ _ _)) (high_join _ _ _)

lemma zero_card (n : ℕ) : Nat.card (ZeroDigits n) = 101^n := by
  have h := Nat.card_congr (digits n)
  rw [Nat.card_prod,Nat.card_zmod,Nat.card_zmod,pow_succ',eq_comm] at h
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 101) h

lemma selected_card (n : ℕ) (P : F → Prop) :
    Nat.card {t : Coeff n // P (reduce n t)} = Nat.card {s : F // P s} * 101^n := by
  rw [Nat.card_congr (selected n P),Nat.card_prod,zero_card]

end Gross.Layer
