import Gross.AlternatingLarge

/-! A lower bound for every proper index via the kernel on cosets. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

lemma proper_core (hc : 8 ≤ card α) {H : Subgroup (alternatingGroup α)}
    (h : H ≠ ⊤) : H.normalCore = ⊥ := by
  refine (normal_cases hc H.normalCore inferInstance).resolve_right ?_
  exact fun he => h (top_unique (he ▸ normalCore_le H))

/-- The faithful action on the cosets of a proper subgroup requires at
least as many letters as the natural one. -/
theorem proper_index (hc : 8 ≤ card α) {H : Subgroup (alternatingGroup α)}
    (h : H ≠ ⊤) : card α ≤ H.index := by
  have hcore : H.normalCore.index ∣ H.index.factorial := by
    rw [normalCore_eq_ker, index_ker, index_eq_card, ← Nat.card_perm]
    exact card_subgroup_dvd_card _
  rw [proper_core hc h,index_bot] at hcore
  have hl := Nat.le_of_dvd (Nat.factorial_pos _) hcore
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have e := two_mul_nat_card_alternatingGroup (α := α)
  rw [Nat.card_perm,Nat.card_eq_fintype_card (α := α)] at e
  by_contra! he
  have hu := hl.trans (Nat.factorial_le (show H.index ≤ card α - 1 by omega))
  have hb := Nat.mul_lt_mul_of_pos_right (show 2 < card α by omega)
    (Nat.factorial_pos (card α - 1))
  rw [Nat.mul_factorial_pred (by omega : card α ≠ 0)] at hb
  omega

theorem doubled_index (hc : 2 ≤ card α) (K : Subgroup (alternatingGroup α)) :
    (K.map (alternatingGroup α).subtype).index = 2 * K.index := by
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  rw [K.index_map_of_injective (alternatingGroup α).subtype_injective,range_subtype,
    alternatingGroup.index_eq_two,mul_comm]

lemma pull_bound {G B : Type} [Group G] [Group B] [Finite G]
    (H : Subgroup G) (f : B →* G) : (H.comap f).index ≤ H.index := by
  rw [index_comap]
  conv_rhs => rw [← relIndex_top_right]
  exact relIndex_le_of_le_right le_top (by rw [relIndex_top_right]; exact index_ne_zero_of_finite)

end Gross.Permutation
