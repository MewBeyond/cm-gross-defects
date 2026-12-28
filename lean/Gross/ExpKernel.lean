import Gross.ExpAlgebra
import Gross.Kernel
import Gross.LogProperties
import Gross.Cyclotomic

/-! The kernel of a normalized logarithm on all nonzero local elements.
A tuple of independent multiplicative coordinates has logarithms
independent modulo the logarithms of algebraic elements. -/

noncomputable section
namespace Gross.Exponential

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Finset

variable {p : ℕ} [hp : Fact p.Prime] {L : Normalized p} {x : ℚ_[p]}

lemma zero_log (hx : x ≠ 0) (h : L.value x = 0) (Y : Set ℚ_[p]) :
    x ∈ known ℚ Y := by
  let c := (p:ℚ_[p])^x.valuation
  have hp0 : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hc : c ≠ 0 := zpow_ne_zero _ hp0
  have hn : ‖x/c‖ = 1 := by
    rw [norm_div,Padic.norm_eq_zpow_neg_valuation hx]
    unfold c
    rw [norm_zpow,Padic.norm_p,inv_zpow,← zpow_neg]
    exact div_self (zpow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero))
  obtain ⟨m,hm,he⟩ := unit_power _ hn
  have hv : L.value ((x/c)^m) = 0 := by
    rw [L.power (div_ne_zero hx hc),L.quotient _ _ hx hc,h,L.on_powers,sub_self,mul_zero]
  have eq : (x/c)^m = 1 :=
    sub_eq_zero.mp (L.small_kernel _ he (by rwa [add_comm,sub_add_cancel]))
  have hz : x/c ∈ known ℚ Y := IsAlgebraic.of_pow hm
    (show (x/c)^m ∈ known ℚ Y by rw [eq]; exact one_mem _)
  rw [← div_mul_cancel₀ x hc]
  exact mul_mem hz (zpow_mem (natCast_mem _ p) _)

lemma powers (L : Normalized p) (hx : x ≠ 0) (n : ℤ) :
    L.value (x^n) = n • L.value x := by
  cases n with
  | ofNat m =>
    rw [Int.ofNat_eq_coe,zpow_natCast,L.power hx,zsmul_eq_mul,Int.cast_natCast]
  | negSucc m =>
    rw [zpow_negSucc,← one_div,L.quotient _ _ one_ne_zero (pow_ne_zero _ hx),L.log_one,
      L.power hx,zsmul_eq_mul,Int.cast_negSucc]
    push_cast
    ring

variable {S T : Type} [Fintype S] [Fintype T]
  {a : S → ℚ_[p]} {y : T → ℚ_[p]}

lemma separate (ha : ∀ i, a i ≠ 0) (hb : ∀ i, IsAlgebraic ℚ (a i))
    (hi : LinearIndependent ℚ (L.value ∘ a)) (hy : ∀ i, y i ≠ 0)
    (ht : AlgebraicIndependent ℚ y) :
    LinearIndependent ℚ (L.value ∘ Sum.elim a y) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro c h
  let f := Sum.elim a y
  have hf (i) : f i ≠ 0 := by
    cases i with
    | inl j => exact ha j
    | inr j => exact hy j
  have hn (i) := zpow_ne_zero (c i) (hf i)
  have he : L.value (∏ i, (f i)^(c i)) = 0 := by
    rw [L.total _ hn]
    simp only [fun i => powers L (hf i) (c i)]
    exact h
  have hr (j : T) : c (.inr j) = 0 := by
    let Y := y '' {j}ᶜ
    let W := known ℚ Y
    let P := ∏ i ∈ univ.erase (.inr j), (f i)^(c i)
    have hm : P ∈ W := by
      apply prod_mem
      rintro (i|i) h'
      · exact zpow_mem (include_alg (hb i)) _
      · have hn' : i ≠ j := fun e => (mem_erase.mp h').1 (congrArg Sum.inr e)
        exact zpow_mem (known_mem ℚ (show y i ∈ Y from ⟨i,hn',rfl⟩)) _
    have hz : P ≠ 0 := prod_ne_zero_iff.mpr (fun i _ => hn i)
    have hall : (y j)^(c (.inr j))*P ∈ W := by
      change (f (.inr j))^(c (.inr j)) * _ ∈ W
      unfold P
      rw [mul_prod_erase univ (fun i => f i ^ c i) (mem_univ (.inr j))]
      exact zero_log (prod_ne_zero_iff.mpr (fun i _ => hn i)) he Y
    by_contra hnz
    apply ((AlgebraicIndependent.iff_transcendental_adjoin_image j).mp ht).2
    have hdiv := div_mem hall hm
    rw [mul_div_cancel_right₀ _ hz] at hdiv
    exact of_zpow hnz hdiv
  have hz := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hi
  rw [Fintype.linearIndependent_iff] at hz
  rw [Fintype.sum_sum_type] at h
  simp only [hr,zero_smul,sum_const_zero,add_zero] at h
  exact Sum.rec (hz (fun j => c (.inl j)) h) hr

end Gross.Exponential
