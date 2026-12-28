import Gross.ComparisonElement
import Gross.Cyclotomic

/-! The anticyclotomic vectors satisfy every principal equation, even
when the element is not among the certified generators. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {d : Table} (h : CheckedRoots p d) (L : Normalized p)
  (c : Tuple Four ℚ_[p])

lemma sum_power (x : FieldK) (hx : x ≠ 0) (n : ℕ) :
    logSum h L (x^n) c = n * logSum h L x c := by
  have he (i : Label) : embedding h i x ≠ 0 := (map_ne_zero_iff _ (embedding h i).injective).mpr hx
  rw [logSum,logSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [logAt,map_pow,L.power (he _)]
  ring

lemma sum_ratio {x y : FieldK} (hx : x ≠ 0) (hy : y ≠ 0) :
    logSum h L (x/y) c = logSum h L x c - logSum h L y c := by
  have he (i : Label) {z : FieldK} (hz : z ≠ 0) : embedding h i z ≠ 0 :=
    (map_ne_zero_iff _ (embedding h i).injective).mpr hz
  rw [logSum,logSum,logSum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [logAt,map_div₀,L.quotient _ _ (he _ hx) (he _ hy)]
  ring

lemma sum_product (f : Label → FieldK) (hn : ∀ i, f i ≠ 0) :
    logSum h L (∏ i, f i) c = ∑ i, logSum h L (f i) c := by
  have he (i : Label) : logAt h L (∏ j, f j) i = ∑ j, logAt h L (f j) i := by
    unfold logAt
    rw [map_prod,L.total (fun j => embedding h i (f j))
      (fun j => (map_ne_zero_iff _ (embedding h i).injective).mpr (hn j)),Finset.mul_sum]
  simp only [logSum,he,Finset.sum_mul,← Finset.sum_add_distrib]
  rw [Finset.sum_comm]

variable (t : Four → ℚ_[p])

def minusTuple (i : Label) := signed (minusMatrix h L).mulVecLin i (0,t)

lemma generator_sum (hd : Divisors p d) (i : Four) :
    logSum h L (element (gen d i).g) (minusTuple h L t) =
      (gen d i).h * ((minusMatrix h L).mulVecLin t i) := by
  have hn : ((gen d i).h:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (hd i).1.ne'
  change _ = (gen d i).h * (∑ j, minusMatrix h L i j * t j)
  rw [logSum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [minusTuple,plus_apply,minus_apply,zero_add,zero_sub,minusMatrix,Matrix.of_apply]
  rw [← mul_assoc ((gen d i).h:ℚ_[p]),mul_div_cancel₀ _ hn]
  ring

lemma primary_sum (hd : Divisors p d) (j : Label) :
    logSum h L (primary d j) (minusTuple h L t) =
      (gen d j.1).h * (minusTuple h L t j).2 := by
  obtain ⟨i,b⟩ := j
  cases b
  · have he : logSum h L (conjugate (element (gen d i).g)) (minusTuple h L t) =
        -logSum h L (element (gen d i).g) (minusTuple h L t) := by
      rw [logSum,logSum,← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [minusTuple,plus_apply,minus_apply,zero_add,zero_sub,swap_log,Bool.not_true,
        Bool.not_false]
      ring
    change logSum h L (conjugate _) _ = _
    rw [he,generator_sum h L t hd]
    simp [minusTuple]
  · simpa [primary,minusTuple] using generator_sum h L t hd i

lemma compare_sum (hd : Divisors p d) (ht : Doubled d) (v : Label → ℕ) :
    logSum h L (compareWith d v) (minusTuple h L t) =
      2 * orderSum v (minusTuple h L t) := by
  have he (i : Label) :
      logSum h L (aligned d v i) (minusTuple h L t) =
      2 * ((v i : ℚ_[p]) * (minusTuple h L t i).2) := by
    rw [aligned,sum_power _ _ _ _ (primary_away hd i).nz,primary_sum h L t hd,Nat.cast_mul]
    have hn : ((gen d i.1).h:ℚ_[p]) * exponentFactor d i.1 = 2 := by
      exact_mod_cast ht i.1
    rw [← hn]
    ring
  rw [compareWith,sum_product h L _ (aligned d v) (fun i => ((primary_away hd i).pow _).nz)]
  simp only [he,← Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,orderSum]

theorem minus_principal (s : Separate p d) (r : Verified p d) (hd : Divisors p d)
    (ht : Doubled d) : Principal h L (minusTuple h L t) := by
  intro x v hx hv
  let u := x^2 / compareWith d v
  have hu : Away p u := (hx.away.pow 2).div (compare_away hd v)
  have he : logSum h L u (minusTuple h L t) = 0 := by
    have hh := equal_logs h s L hu (balanced h r ht hv)
    simp [logSum,hh,minusTuple]
  unfold u at he
  rw [sum_ratio h L _ (pow_ne_zero _ hx.away.nz) (compare_away hd v).nz,
    sum_power h L _ _ hx.away.nz,compare_sum h L t hd ht,Nat.cast_ofNat,sub_eq_zero] at he
  exact mul_left_cancel₀ (by norm_num : (2:ℚ_[p]) ≠ 0) he

end Gross.OcticField
