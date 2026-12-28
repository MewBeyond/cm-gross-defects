import Gross.MovingFrob
import Mathlib.Tactic.Abel

/-! Separation from the T-adic filtration and the prime-power exponent. -/
noncomputable section
namespace Gross.Moving

open Gross.Capitulation Finset Function
set_option autoImplicit false
set_option maxHeartbeats 720000

variable {p a m : ℕ} {A : Type} [AddCommGroup A] {T u : AddMonoid.End A}

lemma commute_difference (p n : ℕ) (h : Commute u T) : Commute u (difference p n T) :=
  ((h.add_right (Commute.one_right u)).pow_right _).sub_right (Commute.one_right u)

lemma depth (hp : p.Prime) (T : AddMonoid.End A) (k i n : ℕ) (hn : k+i ≤ n)
    (x : A) : ∃ y z, difference p n T x = (T^k) y + p^i • z := by
  induction i generalizing n x with
  | zero => exact ⟨0,difference p n T x,by rw [pow_zero,one_smul,map_zero,zero_add]⟩
  | succ i ih =>
    obtain _ | n := n
    · omega
    have hs : k+i ≤ n := by omega
    let w := difference p n T
    obtain ⟨b,hb⟩ := step_pow hp T n
    change difference p (n+1) T = w^p + p • (w*b) at hb
    have he : w^p = w*(w*w^(p-2)) := by
      rw [← pow_succ',← pow_succ',show p-2+1+1=p from by have := hp.two_le; omega]
    obtain ⟨y,z,ha⟩ := ih n hs ((w^(p-2)) x)
    obtain ⟨y',z',ha'⟩ := ih n hs (b x)
    change w _ = _ at ha ha'
    obtain ⟨c,hc⟩ := mod_prime hp T n
    have hv : k ≤ p^n :=
      le_trans (by omega : k ≤ n) (Nat.lt_pow_self hp.one_lt).le
    have h1 : w z = (T^k) ((T^(p^n-k)) z) + p • c z := by
      change difference p n T z = _
      rw [hc,AddMonoidHom.add_apply,on_smul,← on_mul,← pow_add,Nat.add_sub_of_le hv]
    have h2 : w ((T^k) y) = (T^k) (w y) :=
      DFunLike.congr_fun ((commute_difference p n (Commute.refl T)).symm.pow_right k).eq y
    refine ⟨w y + p^i • (T^(p^n-k)) z + p • y',c z + z',?_⟩
    rw [hb,he,AddMonoidHom.add_apply,on_smul,on_mul,on_mul,on_mul,ha,ha',
      map_add w,h2,map_nsmul w,h1,smul_add,smul_add p,map_add,map_add,
      map_nsmul,map_nsmul,smul_add,pow_succ p i,mul_smul,mul_smul,
      ← mul_smul p (p^i),Nat.mul_comm p (p^i),mul_smul]
    abel

def Separated (T : AddMonoid.End A) : Prop :=
  ∀ x : A, (∀ k : ℕ, ∃ y, (T^k) y = x) → x = 0

theorem small (hp : p.Prime) (ha : ∀ x : A, p^a • x = 0) (hT : Separated T) :
    Separates (fun n => difference p n T) := by
  intro x hx
  apply hT
  intro k
  obtain ⟨n,hn,y,hy⟩ := hx (k+a)
  obtain ⟨b,c,hc⟩ := depth hp T k a n hn y
  rw [ha,add_zero] at hc
  exact ⟨b,hc.symm.trans hy⟩

/-- z = 1 + T and sigma = 1 + u. The endomorphism in the varying
quotient is z^(p^n) sigma - 1. -/
theorem mixed (hp : p.Prime) (ha : ∀ x : A, p^a • x = 0)
    (hT : Separated T) (hi : Injective T) (hc : Commute u T)
    (hu : (u+1)^(p^m) = 1) :
    Separates (fun n => (T+1)^(p^n)*(u+1)-1) := by
  have hs := separation (fun n => commute_difference p n hc)
    (difference_inj hp ha hi) (small hp ha hT) (nil hp ha hu)
  have he (n : ℕ) : op u (difference p n T) = (T+1)^(p^n)*(u+1)-1 := by
    rw [op,difference,add_sub_cancel,mul_add,mul_one]
    abel
  simpa only [he] using hs

end Gross.Moving
