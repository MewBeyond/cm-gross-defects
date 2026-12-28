import Gross.CMEmbedding
import Gross.TracePowers
import Gross.LogProperties

/-! A p-unit with unit images at all eight embeddings has equal
logarithms at conjugate places. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue
open scoped Classical ComplexConjugate
set_option autoImplicit false

structure Away (p : ℕ) (x : FieldK) : Prop where
  nz : x ≠ 0
  num : HasDen p x
  den : HasDen p x⁻¹

variable {p : ℕ} {x y : FieldK}

lemma HasDen.bar (h : HasDen p x) : HasDen p (conjugate x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by simpa using hn.map conjugate⟩

lemma Away.one (p : ℕ) : Away p 1 :=
  ⟨one_ne_zero,HasDen.int _ isIntegral_one,by rw [inv_one]; exact HasDen.int _ isIntegral_one⟩

lemma Away.mul (a : Away p x) (b : Away p y) : Away p (x*y) :=
  ⟨mul_ne_zero a.nz b.nz,a.num.mul b.num,by rw [mul_inv]; exact a.den.mul b.den⟩

lemma Away.inv (a : Away p x) : Away p x⁻¹ :=
  ⟨inv_ne_zero a.nz,a.den,by rw [inv_inv]; exact a.num⟩

lemma Away.pow (a : Away p x) (m : ℕ) : Away p (x^m) :=
  ⟨pow_ne_zero m a.nz,a.num.pow m,by rw [← inv_pow]; exact a.den.pow m⟩

lemma Away.bar (a : Away p x) : Away p (conjugate x) :=
  ⟨(map_ne_zero_iff conjugate conjugate.injective).mpr a.nz,a.num.bar,
    by rw [← map_inv₀]; exact a.den.bar⟩

lemma Away.div (a : Away p x) (b : Away p y) : Away p (x/y) := by
  rw [div_eq_mul_inv]
  exact a.mul b.inv

lemma Away.prod {ι : Type} [Fintype ι] {f : ι → FieldK} (h : ∀ i, Away p (f i)) :
    Away p (∏ i, f i) := by
  suffices ∀ t : Finset ι, Away p (∏ i ∈ t, f i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => rw [Finset.prod_empty]; exact Away.one _
  | @insert i t hi ih => rw [Finset.prod_insert hi]; exact (h i).mul ih

variable [hp : Fact p.Prime] {d : Table}

lemma Supported.away (e : Supported p x) : Away p x := by
  obtain ⟨a,n,y,b,h⟩ := e
  have hx : x ≠ 0 := left_ne_zero_of_mul
    (h.trans_ne (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))
  refine ⟨hx,HasDen.int _ a,n,?_⟩
  rwa [← h,mul_right_comm,mul_inv_cancel₀ hx,one_mul]

theorem equal_logs (h : CheckedRoots p d) (s : Separate p d) (L : Normalized p)
    (a : Away p x) (u : ∀ j, ‖embedding h j x‖ = 1) (i : Four) :
    logAt h L x (i,true) = logAt h L x (i,false) := by
  have e := a.div a.bar
  obtain ⟨m,hm,he⟩ := finite_order h s e.nz e.num
    (by rintro ⟨j,b⟩; rw [map_div₀,opposite,norm_div,u,u,div_one])
    (by
      intro σ
      have hn : σ x ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr a.nz
      rw [map_div₀,complex_action,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hn)])
  let f := embedding h (i,true)
  have hf (z : FieldK) (hz : z ≠ 0) : f z ≠ 0 := (map_ne_zero_iff _ f.injective).mpr hz
  have ht := L.power (hf _ e.nz) m
  rw [← map_pow,he,map_one,L.log_one,map_div₀,L.quotient _ _ (hf _ a.nz) (hf _ a.bar.nz)] at ht
  have hz := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  change logAt h L x (i,true) = _
  unfold logAt
  rw [← show embedding h (i,true) (conjugate x) = embedding h (i,false) x from opposite h i true x]
  exact congrArg (_ * ·) hz

end Gross.OcticField
