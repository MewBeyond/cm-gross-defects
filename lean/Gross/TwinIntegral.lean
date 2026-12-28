import Gross.TwinResidues
import Gross.TwinCM
import Gross.TraceBound
import Gross.LocalDen
import Gross.Cyclotomic

/-! Testing every 101-unit. The eight local maps compute both the
field trace and the norm. An element with only powers of 101 in
the denominator and integral images has integral trace. -/

noncomputable section
namespace Gross.Twin

open Function PadicInt Module
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

variable (s : Bool)

lemma full : Bijective (fun j => (OcticField.extendLocal 101).comp (emb s j)) := by
  have hi : Injective (fun j => (OcticField.extendLocal 101).comp (emb s j)) := by
    intro i j e
    apply emb_inj
    apply AlgHom.ext
    intro x
    exact (OcticField.extendLocal 101).injective (DFunLike.congr_fun e x)
  apply hi.bijective_of_nat_card_le
  apply (card_algHom_le_finrank ℚ (K s) (OcticField.CLocal 101)).trans
  rw [degree_eight,Nat.card_eq_fintype_card]
  decide

theorem trace (x : K s) :
    algebraMap ℚ Qp (Algebra.trace ℚ (K s) x) = ∑ i, emb s i x := by
  let e := Equiv.ofBijective _ (full s)
  apply (show Injective (OcticField.extendLocal 101) from (OcticField.extendLocal 101).injective)
  rw [AlgHom.commutes,trace_eq_sum_embeddings,map_sum]
  exact (Fintype.sum_equiv e (fun i => OcticField.extendLocal 101 (emb s i x))
    (fun σ => σ x) (fun _ => rfl)).symm

theorem norm_table (x : K s) :
    algebraMap ℚ Qp (Algebra.norm ℚ x) = ∏ i, emb s i x := by
  let e := Equiv.ofBijective _ (full s)
  apply (show Injective (OcticField.extendLocal 101) from (OcticField.extendLocal 101).injective)
  rw [AlgHom.commutes,Algebra.norm_eq_prod_embeddings,map_prod]
  exact (Fintype.prod_equiv e (fun i => OcticField.extendLocal 101 (emb s i x))
    (fun σ => σ x) (fun _ => rfl)).symm

def Clear (x : K s) : Prop := ∃ n : ℕ, IsIntegral ℤ ((101:K s)^n*x)

structure PUnit (x : K s) : Prop where
  nz : x ≠ 0
  num : Clear s x
  den : Clear s x⁻¹

variable {s} {x y : K s}

lemma Clear.ints (h : IsIntegral ℤ x) : Clear s x := ⟨0,by simpa using h⟩

lemma Clear.mul (a : Clear s x) (b : Clear s y) : Clear s (x*y) := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  exact ⟨m+n,by rw [pow_add,mul_mul_mul_comm]; exact hm.mul hn⟩

lemma Clear.pow (a : Clear s x) (m : ℕ) : Clear s (x^m) := by
  obtain ⟨n,hn⟩ := a
  exact ⟨n*m,by rw [pow_mul,← mul_pow]; exact hn.pow m⟩

lemma Clear.bar (h : Clear s x) : Clear s (Twin.bar s x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by simpa [map_ofNat] using hn.map (Twin.bar s)⟩

lemma PUnit.one (s : Bool) : PUnit s 1 :=
  ⟨one_ne_zero,Clear.ints isIntegral_one,by rw [inv_one]; exact Clear.ints isIntegral_one⟩

lemma PUnit.mul (a : PUnit s x) (b : PUnit s y) : PUnit s (x*y) :=
  ⟨mul_ne_zero a.nz b.nz,a.num.mul b.num,by rw [_root_.mul_inv]; exact a.den.mul b.den⟩

lemma PUnit.inv (a : PUnit s x) : PUnit s x⁻¹ :=
  ⟨inv_ne_zero a.nz,a.den,by rw [inv_inv]; exact a.num⟩

lemma PUnit.pow (a : PUnit s x) (n : ℕ) : PUnit s (x^n) :=
  ⟨pow_ne_zero n a.nz,a.num.pow n,by rw [← inv_pow]; exact a.den.pow n⟩

lemma PUnit.zpow (a : PUnit s x) (n : ℤ) : PUnit s (x^n) := by
  cases n with
  | ofNat m => rw [Int.ofNat_eq_natCast,zpow_natCast]; exact a.pow m
  | negSucc m => rw [zpow_negSucc]; exact (a.pow _).inv

lemma PUnit.bar (a : PUnit s x) : PUnit s (Twin.bar s x) :=
  ⟨(map_ne_zero_iff _ (Twin.bar s).injective).mpr a.nz,a.num.bar,
    by rw [← map_inv₀]; exact a.den.bar⟩

lemma PUnit.div (a : PUnit s x) (b : PUnit s y) : PUnit s (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

lemma PUnit.prod {f : Tag → K s} (h : ∀ i, PUnit s (f i)) : PUnit s (∏ i, f i) := by
  suffices ∀ t : Finset Tag, PUnit s (∏ i ∈ t, f i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact PUnit.one s
  | @insert i t hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

lemma Supported.unit (e : Supported s x) : PUnit s x := by
  obtain ⟨a,n,y,b,h⟩ := e
  have hx : x ≠ 0 := left_ne_zero_of_mul (h.trans_ne (pow_ne_zero _ (by norm_num)))
  refine ⟨hx,Clear.ints a,n,?_⟩
  rwa [← h,mul_right_comm,mul_inv_cancel₀ hx,one_mul]

lemma local_trace (hd : Clear s x) (hn : ∀ j, ‖emb s j x‖ ≤ 1) :
    ∃ a : ℤ, (a:ℚ) = Algebra.trace ℚ (K s) x := by
  obtain ⟨n,hi⟩ := hd
  refine OcticField.rational_integral (p := 101) _ n ?_ ?_
  · have he : IsIntegral ℤ (Algebra.trace ℚ (K s) ((101:K s)^n * x)) :=
      Algebra.isIntegral_trace hi
    have hm : (101:K s)^n*x = (101:ℚ)^n • x := by rw [Algebra.smul_def,map_pow,map_ofNat]
    rw [hm,map_smul,smul_eq_mul] at he
    exact he
  · rw [trace]
    suffices ∀ t : Finset Tag, ‖∑ j ∈ t, emb s j x‖ ≤ 1 from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (Padic.nonarchimedean _ _).trans (max_le (hn i) ih)

def powers (s : Bool) : PowerBasis ℚ (K s) := AdjoinRoot.powerBasis (irreducible s).ne_zero

lemma bounded_order (hx : x ≠ 0) (hd : Clear s x)
    (hl : ∀ j, ‖emb s j x‖ = 1) (hc : ∀ σ : K s →ₐ[ℚ] ℂ, ‖σ x‖ = 1) :
    ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  apply TraceTest.finite_order (powers s) hx hc
  intro n i
  have he : (powers s).basis i = gen s ^ i.val := by rw [PowerBasis.coe_basis]; rfl
  rw [he]
  apply local_trace
  · exact (hd.pow n).mul (Clear.ints ((gen_integral s).pow _))
  · intro j
    rw [map_mul,map_pow,map_pow,emb_gen,norm_mul,norm_pow,norm_pow,hl,one_pow,one_mul]
    exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)

end Gross.Twin
