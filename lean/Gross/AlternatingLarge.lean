import Mathlib.GroupTheory.SpecificGroups.Alternating

/-! Normal subgroups of alternating groups in degree at least eight. Two successive commutators give a three-cycle. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

lemma apart (S : Finset α) (h : S.card + 2 ≤ card α) :
    ∃ b c : α, b ∉ S ∧ c ∉ S ∧ b ≠ c := by
  have hc : 1 < Sᶜ.card := by rw [Finset.card_compl]; omega
  obtain ⟨b,c,hb,hc,hbc⟩ := Finset.one_lt_card_iff.mp hc
  exact ⟨b,c,Finset.mem_compl.mp hb,Finset.mem_compl.mp hc,hbc⟩

lemma moved {g : alternatingGroup α} (h : g ≠ 1) :
    ∃ a : α, g.val a ≠ a := by
  by_contra! e
  exact h (Subtype.ext (Equiv.ext e))

lemma normal_word {N : Subgroup (alternatingGroup α)} (hn : N.Normal)
    {g : alternatingGroup α} (hg : g ∈ N) (u : alternatingGroup α) :
    g * u * g⁻¹ * u⁻¹ ∈ N := by
  rw [mul_assoc g u,mul_assoc]
  exact N.mul_mem hg (hn.conj_mem _ (N.inv_mem hg) _)

lemma shorten (hc : 8 ≤ card α) {N : Subgroup (alternatingGroup α)}
    {g : alternatingGroup α} (hg : ∀ u, g*u*g⁻¹*u⁻¹ ∈ N) (hg1 : g ≠ 1) :
    ∃ f ∈ N, f ≠ 1 ∧ f.val.support.card ≤ 6 := by
  obtain ⟨a,ha⟩ := moved hg1
  obtain ⟨b,c,hb,hd,hbc⟩ := apart ({a,g.val a} : Finset α) (by
    rw [Finset.card_pair ha.symm]
    omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hb hd
  change b ≠ a ∧ b ≠ g.val a at hb
  change c ≠ a ∧ c ≠ g.val a at hd
  let u : alternatingGroup α :=
    ⟨swap a b * swap a c,(isThreeCycle_swap_mul_swap_same hb.1.symm hd.1.symm hbc).mem_alternatingGroup⟩
  have hu : u.val.support = {a,b,c} := by
    change (swap a b * swap a c).support = _
    rw [swap_comm a b,support_swap_mul_swap (by simp [hb.1,hbc,hd.1.symm])]
    exact Finset.insert_comm _ _ _
  refine ⟨g*u*g⁻¹*u⁻¹,hg u,?_,?_⟩
  · intro h
    have he : g*u = u*g := by
      rw [mul_inv_eq_one] at h
      exact (mul_inv_eq_iff_eq_mul).mp h
    have hco : Commute g.val u.val := congrArg Subtype.val he
    have bad := (mem_support_iff_of_commute hco a).mpr (by rw [hu]; simp)
    simp [hu,ha,hb.2.symm,hd.2.symm] at bad
  · change ((g.val * u.val * g.val⁻¹) * u.val⁻¹).support.card ≤ 6
    refine (Finset.card_le_card (support_mul_le _ _)).trans ?_
    refine (Finset.card_union_le _ _).trans ?_
    rw [card_support_conj,support_inv,hu]
    simp [hb.1.symm,hd.1.symm,hbc]

lemma normal_three (hc : 8 ≤ card α) {N : Subgroup (alternatingGroup α)} (hn : N.Normal)
    {f : alternatingGroup α} (hf : f ∈ N) (hf1 : f ≠ 1) (hs : f.val.support.card ≤ 6) :
    N = ⊤ := by
  obtain ⟨a,ha⟩ := moved hf1
  obtain ⟨b,c,hb,hc',hbc⟩ := apart f.val.support (by omega)
  have eb : f.val b = b := notMem_support.mp hb
  have ec : f.val c = c := notMem_support.mp hc'
  have ab : a ≠ b := fun e => ha (e.symm ▸ eb)
  have ac : a ≠ c := fun e => ha (e.symm ▸ ec)
  have fab : f.val a ≠ b := fun e => ab (f.val.injective (e.trans eb.symm))
  let z : alternatingGroup α :=
    ⟨swap b a * swap b c, (isThreeCycle_swap_mul_swap_same ab.symm hbc ac).mem_alternatingGroup⟩
  let w := f*z*f⁻¹*z⁻¹
  have hw : w ∈ N := normal_word hn hf z
  have ht : IsThreeCycle w.val := by
    change IsThreeCycle (f.val * (swap b a * swap b c) * f.val⁻¹ * (swap b a * swap b c)⁻¹)
    have hv : f.val * (swap b a * swap b c) = (swap b (f.val a) * swap b c) * f.val := by
      rw [← mul_assoc,mul_swap_eq_swap_mul f.val,mul_assoc (swap _ _) f.val,
        mul_swap_eq_swap_mul f.val,eb,ec,mul_assoc]
    rw [hv,mul_inv_cancel_right,mul_inv_rev,swap_inv,swap_inv,mul_assoc,swap_mul_self_mul]
    exact isThreeCycle_swap_mul_swap_same fab.symm ab.symm ha
  rw [← SetLike.mem_coe,← Set.singleton_subset_iff] at hw
  exact eq_top_iff.mpr ((ge_of_eq (ht.alternating_normalClosure (by omega))).trans
    (normalClosure_le_normal hw))

/-- Normal subgroups in the range needed for the tower argument. -/
theorem normal_cases (hc : 8 ≤ card α) (N : Subgroup (alternatingGroup α))
    (hn : N.Normal) : N = ⊥ ∨ N = ⊤ := by
  by_cases h : N = ⊥
  · exact Or.inl h
  right
  rw [eq_bot_iff_forall] at h
  push_neg at h
  obtain ⟨g,hg,hg1⟩ := h
  obtain ⟨f,hf,hf1,hs⟩ := shorten hc (normal_word hn hg) hg1
  exact normal_three hc hn hf hf1 hs

/-- A subgroup containing every commutator is the entire group. -/
theorem perfect (hc : 8 ≤ card α) {N : Subgroup (alternatingGroup α)}
    (ha : ∀ u v, u*v*u⁻¹*v⁻¹ ∈ N) : N = ⊤ := by
  have hn : N.Normal := by
    constructor
    intro v hv u
    have e := N.mul_mem (ha u v) hv
    rw [inv_mul_cancel_right] at e
    exact e
  haveI := alternatingGroup.nontrivial_of_three_le_card (by omega : 3 ≤ card α)
  obtain ⟨g,hg⟩ := exists_ne (1 : alternatingGroup α)
  obtain ⟨f,hf,hf1,hs⟩ := shorten hc (ha g) hg
  exact normal_three hc hn hf hf1 hs

end Gross.Permutation
