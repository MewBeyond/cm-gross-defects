import Gross.Moving

/-! The two prime-power congruences underlying separation. The ring may
be noncommutative. No assumption on the order of the finite group of
coefficients apart from the given exponent bound is made. -/
noncomputable section
namespace Gross.Moving

open Gross.Capitulation Finset Function
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {p n a : ℕ} {R : Type} [Ring R]

lemma prime_step (hp : p.Prime) (x : R) :
    ∃ v : R, (x+1)^p - 1 = x^p + p • (x*v) := by
  let q (i : ℕ) := p.choose (i+1) / p
  let v := ∑ i ∈ range (p-1), x^i * ↑(q i)
  have hs : series (x+1) p = x^(p-1) + p • v := by
    rw [expanded]
    calc
      _ = ∑ i ∈ range (p-1+1), x^i * ↑(p.choose (i+1)) := by
        rw [Nat.sub_add_cancel hp.pos]
      _ = x^(p-1) + p • v := by
        rw [sum_range_succ,Nat.sub_add_cancel hp.pos,Nat.choose_self,Nat.cast_one,
          mul_one,add_comm]
        congr 1
        unfold v
        rw [nsmul_eq_mul,mul_sum]
        refine sum_congr rfl ?_
        intro i hi
        have hd : p ∣ p.choose (i+1) := by
          simpa only [pow_one] using
            binom_dvd hp (j := i) (by have := mem_range.mp hi; omega) 1
        have he : p.choose (i+1) = q i * p := (Nat.div_mul_cancel hd).symm
        rw [he,Nat.cast_mul,← mul_assoc,Nat.cast_comm p]
  refine ⟨v,?_⟩
  have he : (x+1-1)*series (x+1) p = (x+1)^p-1 := mul_geom_sum _ _
  rw [← he,hs,add_sub_cancel_right,mul_add,mul_smul_comm,←pow_succ',Nat.sub_add_cancel hp.pos]

lemma lift_power (p : ℕ) (x y : R) (j : ℕ) :
    ∃ b, (x+p • y)^j = x^j+p • b := by
  induction j with
  | zero => exact ⟨0,by rw [pow_zero,pow_zero,smul_zero,add_zero]⟩
  | succ j ih =>
    obtain ⟨b,hb⟩ := ih
    refine ⟨x^j*y + b*(x+p • y),?_⟩
    rw [pow_succ,hb,add_mul,mul_add (x^j),mul_smul_comm,smul_mul_assoc,
      smul_add,pow_succ,add_assoc]

def difference (p n : ℕ) (T : R) : R := (T+1)^(p^n)-1

lemma step_pow (hp : p.Prime) (T : R) (n : ℕ) :
    ∃ b, difference p (n+1) T = (difference p n T)^p + p • (difference p n T*b) := by
  have hs := prime_step hp (difference p n T)
  unfold difference at *
  rw [sub_add_cancel] at hs
  rw [pow_succ,pow_mul]
  exact hs

lemma mod_prime (hp : p.Prime) (T : R) (n : ℕ) :
    ∃ b, difference p n T = T^(p^n)+p • b := by
  induction n with
  | zero => exact ⟨0,by simp [difference]⟩
  | succ n ih =>
    obtain ⟨v,hv⟩ := step_pow hp T n
    obtain ⟨b,hb⟩ := ih
    obtain ⟨w,hw⟩ := lift_power p (T^(p^n)) b p
    refine ⟨w+difference p n T*v,?_⟩
    rw [hv,hb,hw,smul_add,pow_succ p n,pow_mul,add_assoc]

variable {A : Type} [AddCommGroup A] {T u : AddMonoid.End A}

theorem nil (hp : p.Prime) (ha : ∀ x : A, p^a • x = 0) (hu : (u+1)^(p^n) = 1) :
    u^(p^n*a) = 0 := by
  obtain ⟨b,hb⟩ := mod_prime hp u n
  unfold difference at hb
  rw [hu,sub_self] at hb
  have ht : u^(p^n) = p • (-b) := by
    rw [smul_neg]
    exact eq_neg_of_add_eq_zero_left hb.symm
  rw [pow_mul,ht,smul_pow]
  apply AddMonoidHom.ext
  intro x
  rw [on_smul,ha,AddMonoidHom.zero_apply]

lemma power_inj (ht : Injective T) (n : ℕ) : Injective ⇑(T^n) := by
  induction n with
  | zero => exact fun x y h => by simpa only [pow_zero,AddMonoid.End.one_apply] using h
  | succ n ih =>
    rw [pow_succ']
    exact ht.comp ih

theorem difference_inj (hp : p.Prime) (ha : ∀ x : A, p^a • x = 0)
    (ht : Injective T) (n : ℕ) : Injective ⇑(difference p n T) := by
  obtain ⟨b,hb⟩ := mod_prime hp T n
  have aux (i : ℕ) (x : A) (hx : difference p n T x = 0) (hi : p^i • x = 0) :
      x = 0 := by
    induction i generalizing x with
    | zero => simpa using hi
    | succ i ih =>
      have h : p • x = 0 := ih (p • x) (by rw [map_nsmul,hx,smul_zero])
        (by rw [pow_succ,mul_smul] at hi; exact hi)
      rw [hb,AddMonoidHom.add_apply,on_smul,← map_nsmul,h,map_zero,add_zero] at hx
      exact power_inj ht (p^n) (by rw [hx,map_zero])
  intro x y h
  exact sub_eq_zero.mp (aux a (x-y) (by rw [map_sub,h,sub_self]) (ha _))

end Gross.Moving
