import Gross.TwinLogs
import Gross.LocalBasis

/-! Matching orders by a product with integral, possibly negative,
exponents. This avoids any assumption that the displayed units generate
the full group. -/

noncomputable section
namespace Gross.Twin

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 900000

variable (s : Bool)

def primary (i : Tag) :=
  if i.2 then produce s (pi s i.1) else bar s (produce s (pi s i.1))

def weight (i : Tag) (x : K s) : ℤ :=
  ((24 / (pi s i.1).h : ℕ) : ℤ) * ord s x i

def compareWith (x : K s) : K s := ∏ i : Tag, (primary s i)^(weight s i x)

lemma primary_supported (i : Tag) : Supported s (primary s i) := by
  have h := supported s (pi s i.1) (gen_products s i.1).1
  unfold primary
  split
  · exact h
  · exact supported_bar s h

lemma primary_order (i j : Tag) : ord s (primary s i) j =
    if i = j then ((pi s i.1).h:ℤ) else 0 := by
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  have e (d : Bool) : ord s (bar s (produce s (pi s i))) (j,d) =
      ord s (produce s (pi s i)) (j,!d) := by rw [ord,ord,swap]
  by_cases h : i = j
  · subst j
    cases b <;> cases c <;> simp [primary,e,gen_order,chosen]
  · cases b <;> cases c <;> simp [primary,e,gen_order,chosen,h]

lemma compare_unit (x : K s) : PUnit s (compareWith s x) :=
  PUnit.prod fun i => (primary_supported s i).unit.zpow _

lemma compare_norm {x : K s} (hx : x ≠ 0) (i : Tag) :
    ‖emb s i (compareWith s x)‖ = ‖emb s i x‖^24 := by
  have h (j : Tag) : ‖emb s i (primary s j)‖ =
      (101:ℝ)^(-(if j = i then ((pi s j.1).h:ℤ) else 0)) := by
    rw [Padic.norm_eq_zpow_neg_valuation (image_ne (primary_supported s j).unit.nz _)]
    rw [← ord,primary_order]
    norm_num
  rw [compareWith,map_prod,norm_prod,Finset.prod_eq_single i]
  · rw [map_zpow₀,norm_zpow,h,if_pos rfl,Padic.norm_eq_zpow_neg_valuation (image_ne hx _)]
    rw [← zpow_mul,← ord,← zpow_natCast,← zpow_mul]
    have he : ((pi s i.1).h:ℤ) * ((24 / (pi s i.1).h : ℕ):ℤ) = 24 := by
      exact_mod_cast (gen_products s i.1).2.1
    have he' : -((pi s i.1).h:ℤ) * weight s i x = -ord s x i * ((24:ℕ):ℤ) := by
      rw [weight,neg_mul,← mul_assoc,he]
      push_cast
      ring
    rw [he']
    norm_num
  · intro j _ hj
    rw [map_zpow₀,norm_zpow,h,if_neg hj,neg_zero,zpow_zero,one_zpow]
  · simp

variable (L : Normalized 101) (c : Tuple Four Qp)

def test (x : K s) : Qp := ∑ i, Local.pair L (c i) (emb s i x)

lemma test_formula {x : K s} (hx : x ≠ 0) :
    test s L c x = (∑ i, (ord s x i:Qp)*(c i).2) - ∑ i, lg s L x i*(c i).1 := by
  unfold test
  rw [← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Local.apply_pair L _ (image_ne hx i)

lemma test_product {x y : K s} (hx : x ≠ 0) (hy : y ≠ 0) :
    test s L c (x*y) = test s L c x + test s L c y := by
  unfold test
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_mul,(Local.character L (c i)).add _ _ (image_ne hx i) (image_ne hy i)]

lemma test_power {x : K s} (hx : x ≠ 0) (n : ℕ) :
    test s L c (x^n) = n * test s L c x := by
  unfold test
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_pow,(Local.character L (c i)).power (image_ne hx i)]

lemma test_zpow {x : K s} (hx : x ≠ 0) (e : test s L c x = 0) (n : ℤ) :
    test s L c (x^n) = 0 := by
  cases n with
  | ofNat n => rw [Int.ofNat_eq_coe,zpow_natCast,test_power s L c hx,e,mul_zero]
  | negSucc n =>
    have he := test_product s L c (inv_ne_zero hx) hx
    have hz : test s L c 1 = 0 := by simp [test,fun i => (Local.character L (c i)).one]
    rw [inv_mul_cancel₀ hx,e,add_zero,hz] at he
    rw [zpow_negSucc,← inv_pow,test_power s L c (inv_ne_zero hx),← he,mul_zero]

lemma test_compare (h : ∀ i, test s L c (primary s i) = 0) (x : K s) :
    test s L c (compareWith s x) = 0 := by
  let f := fun i => primary s i ^ weight s i x
  have hn (i : Tag) : f i ≠ 0 := zpow_ne_zero _ (primary_supported s i).unit.nz
  have hz : test s L c 1 = 0 := by simp [test,fun i => (Local.character L (c i)).one]
  suffices ∀ a : Finset Tag, test s L c (∏ i ∈ a, f i) = 0 from this _
  intro a
  induction a using Finset.induction_on with
  | empty => simpa using hz
  | @insert i a hi ih =>
    have he : test s L c (f i) = 0 := test_zpow s L c (primary_supported s i).unit.nz (h i) _
    rw [Finset.prod_insert hi,test_product s L c (hn i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => hn j),he,ih,zero_add]

theorem comparison (hp : ∀ i, test s L c (primary s i) = 0)
    (hu : ∀ x, PUnit s x → (∀ i, ‖emb s i x‖ = 1) → test s L c x = 0)
    (x : K s) (hx : PUnit s x) : test s L c x = 0 := by
  let a := compareWith s x
  have ha : PUnit s a := compare_unit s x
  have he := (hx.pow 24).div ha
  have hn (i : Tag) : ‖emb s i (x^24 / a)‖ = 1 := by
    rw [map_div₀,map_pow,norm_div,norm_pow,compare_norm s hx.nz i,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr (image_ne hx.nz i)))]
  have hh := test_product s L c he.nz ha.nz
  rw [div_mul_cancel₀ _ ha.nz,hu _ he hn,test_compare s L c hp,test_power s L c hx.nz,zero_add] at hh
  exact (mul_eq_zero.mp hh).resolve_left (by norm_num)

end Gross.Twin
