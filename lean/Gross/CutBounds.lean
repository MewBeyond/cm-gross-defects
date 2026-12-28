import Gross.SmallCut

/-! Arithmetic of the successive support sizes for one, two and three outputs. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

lemma choose_inc {n a b : ℕ} (hn : 39 ≤ n) (h : a ≤ b) (hb : b ≤ 3) :
    n.choose a ≤ n.choose b := by
  induction b,h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih =>
    exact (ih (by omega)).trans (Nat.choose_le_succ_of_lt_half_left (by omega))

lemma cap_three {n m : ℕ} (hn : 39 ≤ n) (ha : n ≤ 42) (hm : m ≤ 3) :
    n.choose m ≤ 11480 :=
  (choose_inc hn hm le_rfl).trans ((Nat.choose_le_choose 3 ha).trans
    (by decide : Nat.choose 42 3 ≤ 11480))

lemma cut_bound {n m r k i : ℕ} (hn : 40 ≤ n) (ha : n ≤ 42) (hm : m ≤ 3)
    (hk : k < n.choose m) (hr : 1 ≤ r) (hb : r ≤ 3)
    (hi : 2 ≤ i) (hc : i * n.choose r ≤ 2*k) :
    r < m ∧ n.choose r ≤ k ∧
    (n - r ≤ i → r = 1 ∧ m = 3 ∧ i ≤ 574 ∧ n.choose 2 ≤ k) := by
  have hl := Nat.mul_le_mul_right (n.choose r) hi
  have hs : n.choose r ≤ k := by omega
  have lt : r < m := by
    by_contra! he
    exact hk.not_ge ((choose_inc (by omega) he hb).trans hs)
  refine ⟨lt,hs,?_⟩
  intro he
  have ht := cap_three (by omega) ha hm
  have h1 : r = 1 := by
    by_contra h
    have h2 : 780 ≤ n.choose r := by
      apply le_trans (show 780 ≤ n.choose 2 from
        (by decide : 780 ≤ Nat.choose 40 2).trans (Nat.choose_le_choose 2 hn))
      exact choose_inc (by omega) (by omega) hb
    have h3 := Nat.mul_le_mul (show 38 ≤ i by omega) h2
    omega
  subst r
  rw [Nat.choose_one_right] at hc
  have hi' := Nat.mul_le_mul_left i hn
  have ht' := Nat.mul_le_mul_right n he
  have h2 : n.choose 2 ≤ k := by
    rw [Nat.choose_two_right,mul_comm n (n-1)]
    omega
  have h3 : m = 3 := by
    by_contra h
    exact hk.not_ge ((choose_inc (by omega) (by omega) (by decide : 2 ≤ 3)).trans h2)
  exact ⟨rfl,h3,by omega,h2⟩

lemma last_cut_bound {n r k i : ℕ} (hn : 39 ≤ n) (hk : k ≤ 574)
    (hr : 1 ≤ r) (hb : r ≤ 3) (hi : 2 ≤ i) (hc : i * n.choose r ≤ 2*k) :
    r = 1 ∧ i < n-r := by
  have hl := Nat.mul_le_mul_right (n.choose r) hi
  have h1 : r = 1 := by
    by_contra h
    have h2 : 741 ≤ n.choose r :=
      ((by decide : 741 ≤ Nat.choose 39 2).trans (Nat.choose_le_choose 2 hn)).trans
        (choose_inc hn (by omega) hb)
    omega
  subst r
  rw [Nat.choose_one_right] at hc
  have hm := Nat.mul_le_mul_left i hn
  exact ⟨rfl,by omega⟩

end Gross.Permutation
