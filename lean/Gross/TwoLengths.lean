import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-! The residue indices and the minimal principalizing layers. -/

noncomputable section
namespace Gross.TwoPlaces

open Finset
set_option autoImplicit false
set_option maxHeartbeats 760000

/-- A generator in the first projection, subject to the base congruence. -/
lemma lower {p s t c u : ℕ} (hp : 1 < p) (hc : s < c)
    (h : p^s ≡ p^t*u [MOD p^c]) : t ≤ s := by
  by_contra! hn
  have ht : p^(s+1) ∣ p^t*u := dvd_mul_of_dvd_left (pow_dvd_pow _ hn) _
  have hc' : p^(s+1) ∣ p^c := pow_dvd_pow _ hc
  have hl := (h.of_dvd hc').trans (Nat.modEq_zero_iff_dvd.mpr ht)
  have hv := Nat.le_of_dvd (pow_pos (by omega : 0 < p) s)
    (Nat.modEq_zero_iff_dvd.mp hl)
  have := Nat.pow_lt_pow_right hp (show s < s+1 by omega)
  omega

theorem base_congruence {p s t c u v a m : ℕ} (hp : 1 < p)
    (hs : p^s ≡ p^t*u [MOD p^c]) (ht : p^t ≡ p^s*v [MOD p^c])
    (hz : p^c ∣ p^(s+a)) (hi : s+t+a = m+c) :
    (c ≤ s ∧ c ≤ t ∧ a+c ≤ m ∧ s+t = m+c-a) ∨
    (s = t ∧ s < c ∧ s ≤ m ∧ c-s ≤ a ∧ a-(c-s) = m-s ∧
      1 ≡ u [MOD p^(c-s)]) := by
  have hcp : c ≤ s+a := by
    have he := Nat.le_of_dvd (pow_pos (by omega : 0 < p) (s+a)) hz
    by_contra! h
    exact (Nat.pow_lt_pow_right hp h).not_ge he
  by_cases h : s < c
  · have hl := lower hp h hs
    have hr := lower hp (by omega : t < c) ht
    obtain rfl : s = t := by omega
    right
    refine ⟨rfl,h,by omega,by omega,by omega,?_⟩
    have hu : p^s*1 ≡ p^s*u [MOD p^s*p^(c-s)] := by
      rw [mul_one,← pow_add,Nat.add_sub_of_le h.le]
      exact hs
    exact Nat.ModEq.mul_left_cancel' (pow_pos (by omega : 0 < p) s).ne' hu
  · have h' : c ≤ t := by
      by_contra! hn
      have := lower hp hn ht
      omega
    left
    omega

/-- d is the jump in projected index, k the jump in total degree,
s and t the two residue jumps, a and b the class exponents. -/
theorem transitions {a b d k s t : ℕ} (hi : a+d = b+s+t)
    (hs : s ≤ d) (ht : t ≤ d) (hd : d ≤ k)
    (hn : a-s = a-t) :
    a-(b-(k-s)) = min a (k-d+max s t) ∧
    a-(b-(k-t)) = min a (k-d+max s t) ∧
    a-s = a-max s t ∧
    (b ≤ k-s → a ≤ k) ∧
    (k = a → (b ≤ k-s ↔ s = d ∧ t = d) ∧ (b ≤ k-s → b = k-d)) := by
  omega

/-- The factor for the common kernel when it has order two. -/
theorem two_count (n a u : ℕ) :
    (n+1-a)*u + (if n = 0 then 0 else 4*((n-a)*u)) =
      (if a ≤ n then (5*(n-a)+1)*u else 0) := by
  by_cases h : a ≤ n
  · rw [if_pos h]
    by_cases hn : n = 0
    · rw [if_pos hn,show n-a = 0 by omega,show n+1-a = 1 by omega]
      simp
    rw [if_neg hn,show n+1-a = n-a+1 by omega]
    ring
  rw [if_neg h,show n+1-a = 0 by omega,show n-a = 0 by omega]
  simp

/-- Removing the class variable in the plane series. -/
theorem total {R : Type} [CommRing R] (x : R) (c : ℕ) :
    x^c*(1-x)+(1-x)^2*(∑ i ∈ range c, x^i) = 1-x := by
  have h := geom_sum_mul x c
  calc
    _ = x^c*(1-x) + ((∑ i ∈ range c, x^i)*(x-1))*(x-1) := by ring
    _ = 1-x := by rw [h]; ring

end Gross.TwoPlaces
