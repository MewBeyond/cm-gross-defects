import Gross.RootAction

/-! A radical step has abelian quotient since the base contains the algebraic constants. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {α : Type} {E : IntermediateField ℚ K}
    {L : K → K} {w : K} {r : α → K} {n : ℤ}

lemma scalar (h : Constants L E) (hn : n ≠ 0) (hw : w^n ∈ E)
    {σ : K ≃+* K} (hσ : Over E σ) : ∃ a ∈ E, σ w = a*w := by
  by_cases h0 : w = 0
  · exact ⟨1,E.one_mem,by rw [h0,map_zero,one_mul]⟩
  refine ⟨σ w / w,h.alg (of_zpow hn ?_), (div_mul_cancel₀ _ h0).symm⟩
  rw [div_zpow,← map_zpow₀,hσ _ hw,div_self (zpow_ne_zero _ h0)]
  exact one_mem _

lemma radical_commutes (h : Constants L E) (hn : n ≠ 0) (hw : w^n ∈ E)
    {σ τ : K ≃+* K} (hσ : Over E σ) (hτ : Over E τ) :
    σ (τ w) = τ (σ w) := by
  obtain ⟨a,ha,ea⟩ := scalar h hn hw hσ
  obtain ⟨b,hb,eb⟩ := scalar h hn hw hτ
  rw [eb,ea,map_mul,hσ _ hb,ea,map_mul,hτ _ ha,eb,mul_left_comm]

theorem radical_action (h : Constants L E) (hn : n ≠ 0) (hw : w^n ∈ E) :
    ∀ g ∈ groupOf r E, ∀ k ∈ groupOf r E,
      g*k*g⁻¹*k⁻¹ ∈ groupOf r (extend E w) := by
  rintro g ⟨σ,hσ,a⟩ k ⟨τ,hτ,b⟩
  refine ⟨_,adjoin_action (comp_over (comp_over (comp_over hσ hτ) (inv_over hσ)) (inv_over hτ)) ?_,
    comp_acts (comp_acts (comp_acts a b) (inv_acts a)) (inv_acts b)⟩
  change σ (τ (σ.symm (τ.symm w))) = w
  rw [← radical_commutes h hn hw (inv_over hτ) (inv_over hσ),τ.apply_symm_apply,
    σ.apply_symm_apply]

end Gross.LogTower
