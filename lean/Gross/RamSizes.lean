import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith

/-! Sizes of the wild orbits and the odd Frobenius tests for a negative sign. -/

noncomputable section
namespace Gross.Ram

open Finset
set_option autoImplicit false

def directions (p a t : ℕ) : ℕ := ∑ i ∈ range t, (p^a)^i

lemma greater {p a : ℕ} (hp : 1 < p) (ha : 0 < a) : 1 < p^a := by
  simpa only [pow_zero] using Nat.pow_lt_pow_right hp ha

lemma powers {p a b : ℕ} (hp : 1 < p) (h : p^a-1 ∣ p^b-1) : a ∣ b := by
  have e := Nat.mod_eq_zero_of_dvd h
  rw [Nat.pow_sub_one_mod_pow_sub_one] at e
  apply Nat.dvd_of_mod_eq_zero
  by_contra hn
  have ht := greater hp (Nat.pos_of_ne_zero hn)
  omega

lemma order_size {p a t : ℕ} (hp : 1 < p) (ha : 0 < a) :
    p^(a*t)-1 = (p^a-1)*directions p a t := by
  have h := greater hp ha
  rw [directions,Nat.geomSum_eq h,pow_mul,Nat.mul_div_cancel' (Nat.sub_one_dvd_pow_sub_one _ _)]

/-- The two equalities are equality of cardinalities and equality after
taking wild inertia invariants, when the orbit of size p^b becomes a point. -/
theorem shape {p a b x y : ℕ} (hp : 1 < p) (ha : 0 < a) (hy : 1 < y)
    (h : 1+x = y+p^b) (hi : x = p^a*y) :
    ∃ t ≥ 2, b = a*t ∧ y = directions p a t ∧
      1+x = directions p a (t+1) ∧ x = p^a*directions p a t := by
  have hq := greater hp ha
  have eq : p^b-1 = (p^a-1)*y := by
    rw [Nat.sub_mul,one_mul]
    omega
  obtain ⟨t,ht⟩ := powers hp (show p^a-1 ∣ p^b-1 from ⟨y,eq⟩)
  have he : y = directions p a t := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < p^a-1 by omega)
    rw [← eq,ht,order_size hp ha]
  have hl : 2 ≤ t := by
    by_contra hn
    have : t = 0 ∨ t = 1 := by omega
    rcases this with e | e <;> rw [e] at he <;> simp [directions] at he <;> omega
  refine ⟨t,hl,ht,he,?_,by rw [hi,he]⟩
  rw [h,ht,pow_mul,he,directions,directions,Finset.sum_range_succ]

/-- Fixed-point counts for a tame inertia generator are either zero or
the entire orbit. On a set with trivial inertia, Frobenius fixes a point
precisely in degree one. -/
def Tame (x i f : ℕ) : Prop := (i = 0 ∨ i = x) ∧ (i = x → (f > 0 ↔ x = 1))

theorem singleton {x y z i j k f g h : ℕ}
    (tx : Tame x i f) (ty : Tame y j g) (tz : Tame z k h)
    (s : 1+x = y+z) (a : 1+i = j+k) (b : 1+f = g+h) :
    y = 1 ∨ z = 1 := by
  rcases tx with ⟨t₁,_⟩
  rcases ty with ⟨t₃,t₄⟩
  rcases tz with ⟨t₅,t₆⟩
  by_cases he : i = x
  · have u : j = y := by omega
    have v : k = z := by omega
    have r := (t₄ u).mp
    have q := (t₆ v).mp
    omega
  · omega

/-- Test the cyclic action on the projective hyperplane directions. -/
def Negative (p a t : ℕ) : Prop :=
  ∀ j : ℕ, Odd j → Nat.Coprime (p^j-1) (directions p a t)

lemma residue {p a d : ℕ} (hp : 1 < p) (ha : 0 < a) (h : d ∣ p^a-1) (t : ℕ) :
    d ∣ directions p a t ↔ d ∣ t := by
  have e := (Nat.modEq_iff_dvd' (greater hp ha).le).mpr h
  have u : Nat.ModEq d t (directions p a t) := by
    induction t with
    | zero => simp [directions,Nat.ModEq]
    | succ i ih =>
      change Nat.ModEq d (i+1) (∑ k ∈ range (i+1), (p^a)^k)
      rw [Finset.sum_range_succ]
      simpa only [one_pow] using ih.add (e.pow i)
  rw [Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero,← u]

lemma power_forced {p a t : ℕ} (hp : 1 < p) (ha : 0 < a) (ht : 2 ≤ t)
    (h : Negative p a t) : ∃ k, t = 2^k := by
  obtain ⟨u,j,hj,he⟩ := Nat.exists_eq_two_pow_mul_odd
    (show a*t ≠ 0 from Nat.ne_of_gt (Nat.mul_pos ha (show 0 < t by omega)))
  have hd : p^j-1 ∣ p^(a*t)-1 :=
    Nat.pow_sub_one_dvd_pow_sub_one p (by rw [he]; exact dvd_mul_left _ _)
  rw [order_size hp ha] at hd
  have hy := powers hp ((h j hj).dvd_of_dvd_mul_right hd)
  have hv : a*t ∣ a*2^u := by
    rw [he,mul_comm a]
    exact Nat.mul_dvd_mul_left _ hy
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (Nat.dvd_of_mul_dvd_mul_left ha hv)
  exact ⟨k,hk⟩

lemma two_forced {p a t : ℕ} (hp : p.Prime) (ha : 0 < a) (ht : 2 ≤ t)
    (h : Negative p a t) : p = 2 := by
  obtain ⟨k,e⟩ := power_forced hp.one_lt ha ht h
  have hk : 0 < k := by
    by_contra hn
    rw [show k = 0 by omega,pow_zero] at e
    omega
  have hd : 2 ∣ t := e.symm ▸ dvd_pow_self 2 (Nat.ne_of_gt hk)
  rcases hp.eq_two_or_odd' with he | ho
  · exact he
  · have hm : 2 ∣ p^a-1 := ((show Odd (p^a) from ho.pow).tsub_odd odd_one).two_dvd
    have u := (residue hp.one_lt ha hm t).mpr hd
    have v : 2 ∣ p^1-1 := by simpa using (ho.tsub_odd odd_one).two_dvd
    have hf := Nat.eq_one_of_dvd_coprimes (h 1 odd_one) v u
    contradiction

theorem negative_iff {p a t : ℕ} (hp : p.Prime) (ha : 0 < a) (ht : 2 ≤ t) :
    Negative p a t ↔ p = 2 ∧ ∃ k, t = 2^k := by
  refine ⟨fun h => ⟨two_forced hp ha ht h,power_forced hp.one_lt ha ht h⟩,?_⟩
  rintro ⟨rfl,k,rfl⟩ j hj
  let d := Nat.gcd (2^j-1) (directions 2 a (2^k))
  have h₁ : d ∣ 2^j-1 := Nat.gcd_dvd_left _ _
  have h₂ : d ∣ directions 2 a (2^k) := Nat.gcd_dvd_right _ _
  have h₃ : d ∣ 2^(a*2^k)-1 := by
    rw [order_size hp.one_lt ha]
    exact dvd_mul_of_dvd_right h₂ _
  have h₄ := Nat.dvd_gcd h₁ h₃
  rw [Nat.pow_sub_one_gcd_pow_sub_one] at h₄
  have hc := Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left j (a*2^k))
    (hj.coprime_two_right.pow_right k)
  have h₅ := hc.dvd_of_dvd_mul_right (Nat.gcd_dvd_right j (a*2^k))
  have h₆ := h₄.trans (Nat.pow_sub_one_dvd_pow_sub_one 2 h₅)
  have h₇ := (residue hp.one_lt ha h₆ (2^k)).mp h₂
  have h₈ : Odd (2^a-1) := by
    have he := dvd_pow_self 2 (Nat.ne_of_gt ha)
    exact Nat.Even.sub_odd (greater hp.one_lt ha).le (even_iff_two_dvd.mpr he) odd_one
  exact Nat.eq_one_of_dvd_coprimes (h₈.coprime_two_right.pow_right k) h₆ h₇

end Gross.Ram
