import Gross.FactorBatches

/-! Free operations and polynomial steps on independent factors. -/

noncomputable section
namespace Gross.Factors

open Subgroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {G : Type} [Group G]

variable {A J : Subgroup G} {n : ℕ}

lemma Weight.perfect (w : Weight A n)
    (hc : ∀ x ∈ A, ∀ y ∈ A, x*y*x⁻¹*y⁻¹ ∈ J) : A ≤ J := by
  have hn : (J.subgroupOf A).Normal := by
    constructor
    intro x hx y
    have h := J.mul_mem (hc _ y.property _ x.property) (show x.val ∈ J from hx)
    rw [inv_mul_cancel_right] at h
    exact h
  letI := w.simple
  rcases hn.eq_bot_or_eq_top with e|e
  · obtain ⟨x,hx,y,hy,h⟩ := w.nonabelian
    let a : A := ⟨x,hx⟩
    let b : A := ⟨y,hy⟩
    have g : a*b*a⁻¹*b⁻¹ ∈ J.subgroupOf A := hc _ hx _ hy
    rw [e,mem_bot,mul_inv_eq_one,mul_inv_eq_iff_eq_mul] at g
    exact (h (congrArg Subtype.val g)).elim
  intro x hx
  have g : (⟨x,hx⟩ : A) ∈ J.subgroupOf A := by rw [e]; exact mem_top _
  exact g

open Equiv Permutation Finset
variable {ι α : Type} [Fintype α] {S : ι → Subgroup (Perm α)} {d : ι → ℕ}

/-- At a paid step charge exactly the coordinates whose full symmetry
has been lost. No independence assumption on any intermediate group
is required. -/
theorem Family.necessary (w : Family S d) {H F : Subgroup (Perm α)}
    {ds : List ℕ} (h : Chain H ds F) (s : Finset ι)
    (hi : ∀ i ∈ s, S i ≤ H) (hf : ∀ i ∈ s, ¬ S i ≤ F) :
    Batches d s ds := by
  induction h generalizing s with
  | last H =>
    have e : s = ∅ := eq_empty_iff_forall_notMem.mpr
      fun i h' => hf i h' (hi i h')
    rw [e]
    exact .empty _
  | @next H J F b bs he _ ih =>
    rcases he with ha|hp
    · exact .skip (ih s (fun i h' => (w.weights i).perfect
        (fun _ hx _ hy => ha _ (hi i h' hx) _ (hi i h' hy))) hf)
    let t := s.filter fun i => ¬ S i ≤ J
    have a := w.index (H := H) (J := J) t
      (fun i h' => hi i (mem_filter.mp h').1) (fun _ h' => (mem_filter.mp h').2)
    refine .pay (filter_subset _ _) (a.trans hp) (ih _ ?_ ?_)
    · intro i h'
      obtain ⟨p,q⟩ := mem_sdiff.mp h'
      exact Classical.byContradiction fun e => q (mem_filter.mpr ⟨p,e⟩)
    exact fun i h' => hf i (mem_sdiff.mp h').1

end Gross.Factors
