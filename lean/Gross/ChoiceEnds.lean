import Gross.ChoiceDual

/-! One or two blocks and the cases of zero or one dual condition. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I G : Type} [Field K] [AddCommGroup G] [Module K G]
    {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable [Fintype I] [FiniteDimensional K G] [∀ i, FiniteDimensional K (E i)]

variable (π : (Π i, E i) →ₗ[K] G)

theorem two_blocks (h : Fintype.card I = 2) :
    feasible π 2 ↔ ∀ i, ¬ Injective (col π i) := by
  have e : finrank K (Dual K G) = finrank K G := Subspace.dual_finrank_eq
  have iff : ProperRows π ⊤ ↔ ∀ i, ¬ Injective (col π i) := by
    unfold ProperRows
    apply forall_congr'
    intro i
    rw [rows,Submodule.map_top,LinearMap.finrank_range_dualMap_eq_finrank_range]
    constructor
    · intro h hi
      exact h.ne (LinearMap.finrank_range_of_inj hi)
    · intro hi
      have h0 := (col π i).finrank_range_add_finrank_ker
      have h1 : ⊥ < LinearMap.ker (col π i) :=
        bot_lt_iff_ne_bot.mpr (mt LinearMap.ker_eq_bot.mp hi)
      have h2 := finrank_lt_finrank_of_lt h1
      rw [finrank_bot] at h2
      omega
  constructor
  · intro hf
    obtain ⟨_,Y,hy,hd⟩ := upper π hf
    have he : Y = ⊤ := Submodule.eq_of_le_of_finrank_eq le_top (by
      rw [finrank_top]
      omega)
    rw [he] at hy
    exact iff.mp hy
  · intro hi
    exact lower π (iff.mpr hi) (by rw [finrank_top]; omega)

theorem slack (hd : finrank K G + 2 ≤ Fintype.card I)
    (he : ∀ i, 0 < finrank K (E i)) : feasible π 2 :=
  lower π (Y := ⊥) (by
    intro i
    have h := bound π ⊥ i
    rw [finrank_bot] at h
    exact lt_of_le_of_lt h (he i)) (by omega)

/-- When one dual direction is needed, at most one block of rank one
can impose a vanishing equation here. -/
theorem one_row (hd : finrank K G + 1 = Fintype.card I)
    (hg : 2 ≤ finrank K G) (a : I) (ha : 0 < finrank K (E a))
    (he : ∀ i, i ≠ a → 2 ≤ finrank K (E i)) : feasible π 2 := by
  obtain ⟨v,hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp ha
  let U := (K ∙ col π a v).dualAnnihilator
  have hk : finrank K (K ∙ col π a v) ≤ 1 := by
    by_cases h : col π a v = 0
    · rw [h,span_singleton_eq_bot.mpr rfl,finrank_bot]
      exact Nat.zero_le _
    rw [finrank_span_singleton h]
  have hn := Subspace.finrank_add_finrank_dualAnnihilator_eq (K ∙ col π a v)
  change _ + finrank K U = _ at hn
  obtain ⟨Y,hy,h1⟩ := shrink U 1 (by omega)
  apply lower π (Y := Y) _ (by omega)
  intro i
  by_cases hi : i = a
  · subst i
    have hv' : v ∈ (rows π Y a).dualCoannihilator :=
      (annihilates π Y a v).mpr fun y h =>
        (annihilates_iff _ _).mp (hy h)
    have ht := Subspace.finrank_add_finrank_dualCoannihilator_eq (rows π Y a)
    have hp : 0 < finrank K (rows π Y a).dualCoannihilator := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨_,hv'⟩,fun hx => hv (congrArg Subtype.val hx)⟩
    omega
  have := bound π Y i
  have := he i hi
  omega

end Gross.Choice
