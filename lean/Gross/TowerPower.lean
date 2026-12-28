import Gross.TowerBase

/-! A dependent step produces an old logarithm and a power in the
current field. The integer dependence can involve any finite number
of logarithms of algebraic arguments. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [CharZero K] {S : Type} [Fintype S]
    {L : K → K} {x : K} {y : S → K} {E : IntermediateField ℚ K}

def more (x : K) (y : S → K) : Option S → K
  | none => x
  | some i => y i

/-- These inclusions express the choice of initial field. -/
structure Constants (L : K → K) (E : IntermediateField ℚ K) : Prop where
  alg : known ℚ (∅ : Set K) ≤ E.toSubfield
  logs : base L ⊆ (E : Set K)

omit [Fintype S] [CharZero K] in
lemma more_ne (hx : x ≠ 0) (hy : ∀ i, y i ≠ 0) (i) : more x y i ≠ 0 := by
  cases i with
  | none => exact hx
  | some j => exact hy j

theorem power_step (H : Input L) (hE : Constants L E)
    (hy : ∀ i, y i ≠ 0) (hf : Free L y)
    (he : ∀ i, y i ∈ E) (hl : ∀ i, L (y i) ∈ E) (hx : x ≠ 0)
    (h : ¬ Free L (more x y)) :
    L x ∈ E ∧ ∃ n : ℤ, n ≠ 0 ∧ x^n ∈ E := by
  by_contra hn
  apply h
  intro J inst b hb hi
  choose a ha hq hv using (show ∀ i, ∃ t, t ≠ 0 ∧ IsAlgebraic ℚ t ∧ L t = b i from hb)
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let n := c (.inr none)
  let u := fun i => c (.inl i)
  let v := fun i => c (.inr (some i))
  rw [Fintype.sum_sum_type,Fintype.sum_option] at hc
  change (∑ i, u i • b i) + (n • L x + ∑ j, v j • L (y j)) = 0 at hc
  have hn0 : n = 0 := by
    by_contra he0
    apply hn
    constructor
    · have hb' : (∑ i, u i • b i) ∈ E := by
        simp only [zsmul_eq_mul]
        exact E.sum_mem fun i _ => E.mul_mem (intCast_mem _ _) (hE.logs (hb i))
      have ht' : (∑ j, v j • L (y j)) ∈ E := by
        simp only [zsmul_eq_mul]
        exact E.sum_mem fun j _ => E.mul_mem (intCast_mem _ _) (hl j)
      have hq' : n • L x = -((∑ i, u i • b i) + ∑ j, v j • L (y j)) := by
        rw [eq_neg_iff_add_eq_zero]
        simpa only [add_assoc,add_left_comm,add_comm] using hc
      have hm : n • L x ∈ E := by
        rw [hq']
        exact E.neg_mem (E.add_mem hb' ht')
      rw [zsmul_eq_mul] at hm
      have hw := E.div_mem hm (intCast_mem E n)
      rwa [mul_div_cancel_left₀ _ (Int.cast_ne_zero.mpr he0)] at hw
    · refine ⟨n,he0,?_⟩
      let f := Sum.elim a (more x y)
      have hn' : ∀ i, f i ≠ 0 := Sum.rec ha (more_ne hx hy)
      have ht : (∑ i, c i • L (f i)) = 0 := by
        rw [Fintype.sum_sum_type,Fintype.sum_option]
        simp only [f,Sum.elim_inl,Sum.elim_inr,more,hv]
        exact hc
      have hm : (∏ i, (f i)^(c i)) ∈ E := hE.alg (H.clear _ f c hn' ht)
      rw [Fintype.prod_sum_type,Fintype.prod_option] at hm
      change (∏ i, (a i)^(u i)) * (x^n * ∏ j, (y j)^(v j)) ∈ E at hm
      have ha' : (∏ i, (a i)^(u i)) ∈ E :=
        E.prod_mem fun i _ => zpow_mem (show a i ∈ E from hE.alg (include_alg (hq i))) _
      have hb' : (∏ j, (y j)^(v j)) ∈ E :=
        E.prod_mem fun j _ => zpow_mem (he j) _
      have hna := Finset.prod_ne_zero_iff.mpr (fun i (_ : i ∈ Finset.univ) =>
        zpow_ne_zero (u i) (ha i))
      have hnb := Finset.prod_ne_zero_iff.mpr (fun j (_ : j ∈ Finset.univ) =>
        zpow_ne_zero (v j) (hy j))
      have hw := E.div_mem (E.div_mem hm ha') hb'
      rwa [mul_div_cancel_left₀ _ hna,mul_div_cancel_right₀ _ hnb] at hw
  rw [hn0,zero_smul,zero_add] at hc
  have hr := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr (hf J b hb hi)
  rw [Fintype.linearIndependent_iff] at hr
  have ht := hr (Sum.elim u v) (by rw [Fintype.sum_sum_type]; exact hc)
  rintro (i|(_|i))
  · exact ht (.inl i)
  · exact hn0
  exact ht (.inr i)

end Gross.LogTower
