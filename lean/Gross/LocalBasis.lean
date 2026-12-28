import Gross.LocalRigidity

/-! The two local coordinates used by the octic computation. -/

noncomputable section
namespace Gross.Local

open scoped Classical
set_option autoImplicit false
variable {p : ℕ} [hp : Fact p.Prime] {x : ℚ_[p]}

theorem continuous_order (hx : x ≠ 0) :
    ContinuousAt (fun y : ℚ_[p] => (y.valuation : ℚ_[p])) x := by
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨‖x‖,norm_pos_iff.mpr hx,?_⟩
  intro y hy
  rw [dist_eq_norm] at hy
  have ha := Padic.norm_eq_of_norm_sub_lt_right hy
  have hn := norm_ne_zero_iff.mp (ha.trans_ne (norm_ne_zero_iff.mpr hx))
  rw [Padic.norm_eq_zpow_neg_valuation hn,Padic.norm_eq_zpow_neg_valuation hx,
    zpow_right_inj₀ (Nat.cast_pos.mpr hp.out.pos) (by exact_mod_cast hp.out.ne_one),
    neg_inj] at ha
  simpa only [ha,dist_self] using hε

def scale (p : ℕ) [Fact p.Prime] : ℚ_[p] := ((p:ℚ_[p])-1)/p

lemma scale_ne (p : ℕ) [hp : Fact p.Prime] : scale p ≠ 0 :=
  div_ne_zero (sub_ne_zero.mpr (by exact_mod_cast hp.out.ne_one))
    (Nat.cast_ne_zero.mpr hp.out.ne_zero)

variable (L : Normalized p)

def pair : (ℚ_[p] × ℚ_[p]) →ₗ[ℚ_[p]] (ℚ_[p] → ℚ_[p]) where
  toFun c y := if y = 0 then 0 else (y.valuation:ℚ_[p])*c.2 - scale p*L.value y*c.1
  map_add' a b := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy,if_false,Pi.add_apply,Prod.fst_add,Prod.snd_add]; ring
  map_smul' t a := by
    funext y
    by_cases hy : y = 0
    · simp [hy]
    · simp only [hy,if_false,Pi.smul_apply,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,
        RingHom.id_apply]
      ring

theorem apply_pair (c : ℚ_[p] × ℚ_[p]) (hx : x ≠ 0) :
    pair L c x = (x.valuation:ℚ_[p])*c.2 - scale p*L.value x*c.1 := if_neg hx

theorem character (c : ℚ_[p] × ℚ_[p]) : Character (pair L c) where
  zero := if_pos rfl
  add x y hx hy := by
    rw [apply_pair L c (mul_ne_zero hx hy),apply_pair L c hx,apply_pair L c hy,
      Padic.valuation_mul hx hy,L.mul _ _ hx hy,Int.cast_add]
    ring
  cont x hx := by
    have ht : ContinuousAt (fun y : ℚ_[p] =>
        (y.valuation:ℚ_[p])*c.2 - scale p*L.value y*c.1) x :=
      ((continuous_order hx).mul continuousAt_const).sub
        ((continuousAt_const.mul (L.continuous_nonzero x hx)).mul continuousAt_const)
    exact ht.congr_of_eventuallyEq ((eventually_ne_nhds hx).mono fun _ h => apply_pair L c h)

lemma at_prime (c : ℚ_[p] × ℚ_[p]) : pair L c p = c.2 := by
  rw [apply_pair L c (Nat.cast_ne_zero.mpr hp.out.ne_zero),L.at_p,Padic.valuation_p]
  simp

lemma at_unit (c : ℚ_[p] × ℚ_[p]) :
    pair L c (generator p) = -(scale p*L.value (generator p))*c.1 := by
  have he := (inside p).unit
  rw [Padic.norm_eq_zpow_neg_valuation (inside p).nz,
    zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast hp.out.ne_one),neg_eq_zero] at he
  rw [apply_pair L c (inside p).nz,he,Int.cast_zero,zero_mul,zero_sub,neg_mul]

theorem pair_injective : Function.Injective (pair L) := by
  intro a b h
  have h₁ := congrFun h (generator p)
  have h₂ := congrFun h p
  rw [at_unit,at_unit] at h₁
  rw [at_prime,at_prime] at h₂
  exact Prod.ext (mul_left_cancel₀ (neg_ne_zero.mpr (mul_ne_zero (scale_ne p) (nonzero L))) h₁) h₂

theorem basis (f : ℚ_[p] → ℚ_[p]) : Character f ↔ ∃! c, pair L c = f := by
  constructor
  · intro h
    let c : ℚ_[p] × ℚ_[p] := (f (generator p) / (-(scale p*L.value (generator p))),f p)
    have h₁ : (pair L c - f) (generator p) = 0 := by
      rw [Pi.sub_apply,sub_eq_zero,at_unit]
      exact mul_div_cancel₀ _ (neg_ne_zero.mpr (mul_ne_zero (scale_ne p) (nonzero L)))
    have h₂ : (pair L c - f) p = 0 := by rw [Pi.sub_apply,at_prime]; exact sub_self (f p)
    have ht := sub_eq_zero.mp (((character L c).sub h).detect h₁ h₂)
    exact ⟨c,ht,fun _ he => pair_injective L (he.trans ht.symm)⟩
  · rintro ⟨c,rfl,_⟩
    exact character L c

end Gross.Local
