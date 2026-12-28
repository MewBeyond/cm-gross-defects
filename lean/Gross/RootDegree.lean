import Gross.RootRegular

/-! The orbit on a chosen root bounds the index, without a separability assumption. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Polynomial Subgroup

omit [CharZero K] in
lemma root_bound {F : Type} [Field F] [Algebra F K] (p : Polynomial F) :
    Nat.card (p.rootSet K) ≤ p.natDegree := by
  rw [rootSet_def]
  change Nat.card ↥((p.aroots K).toFinset) ≤ p.natDegree
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  refine (Multiset.toFinset_card_le _).trans ?_
  unfold aroots
  exact (card_roots' _).trans natDegree_map_le

variable {α : Type} {E : IntermediateField ℚ K}
    {w : K} {r : α → K}

theorem polynomial_index (p : Polynomial E) (hp : p ≠ 0) (hw : aeval w p = 0) :
    (groupOf r (extend E w)).relIndex (groupOf r E) ≤ p.natDegree := by
  let H := groupOf r E
  let J := groupOf r (extend E w)
  let B := J.subgroupOf H
  let Q := H ⧸ B
  have lifts : ∀ q : Q, ∃ σ, Over E σ ∧ Acts r σ q.out.val := fun q => q.out.property
  choose σ hσ a using lifts
  have ht (q : Q) : σ q w ∈ p.rootSet K :=
    rootSet_maps_to' (fun x => x) (baseAut (hσ q)).toAlgHom (mem_rootSet.mpr ⟨hp,hw⟩)
  let f : Q → p.rootSet K := fun q => ⟨_,ht q⟩
  have hi : Function.Injective f := by
    intro x y e
    have he : σ x w = σ y w := congrArg Subtype.val e
    have hb : x.out⁻¹ * y.out ∈ B := by
      refine ⟨(σ y).trans (σ x).symm,adjoin_action (comp_over (inv_over (hσ x)) (hσ y)) ?_,
        comp_acts (inv_acts (a x)) (a y)⟩
      rw [RingEquiv.trans_apply,← he,RingEquiv.symm_apply_apply]
    have eq := QuotientGroup.eq.mpr hb
    rwa [QuotientGroup.out_eq',QuotientGroup.out_eq'] at eq
  exact (Nat.card_le_card_of_injective f hi).trans (root_bound p)

end Gross.LogTower
