import Gross.RootBudget
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-! Relative index when several simple permutation groups act independently. -/

noncomputable section
namespace Gross.Factors

open Subgroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {G : Type} [Group G]

/-- The numerical and group theoretic conditions on a charged coordinate. -/
structure Weight (A : Subgroup G) (n : ℕ) : Prop where
  simple : IsSimpleGroup A
  nonabelian : ∃ x ∈ A, ∃ y ∈ A, x*y ≠ y*x
  lower : 2 ≤ n
  size : n*n ≤ Nat.card A
  price : ∀ T : Subgroup A, T ≠ ⊤ → n ≤ T.index

def Apart (A B : Subgroup G) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, x*y = y*x

variable {A B C J : Subgroup G} {n : ℕ}

lemma Apart.norm (ha : Apart B A) : B ≤ A.normalizer := by
  intro b hb
  rw [mem_normalizer_iff]
  intro a
  constructor
  · intro h
    rwa [ha _ hb _ h,mul_inv_cancel_right]
  intro h
  have q := ha _ hb _ h
  rw [mul_assoc (b*a) b⁻¹,inv_mul_cancel,mul_one] at q
  exact (mul_left_cancel q) ▸ h

lemma lift_pair (hn : J ≤ A.normalizer) (hb : B ≤ J ⊔ A)
    {b : G} (h : b ∈ B) : ∃ a : A, b*a.val ∈ J := by
  have e : b ∈ (↑(J ⊔ A) : Set G) := hb h
  rw [coe_mul_of_left_le_normalizer_right _ _ hn] at e
  obtain ⟨j,hj,a,ha,rfl⟩ := e
  exact ⟨⟨a⁻¹,A.inv_mem ha⟩,by change j*a*a⁻¹ ∈ J; rwa [mul_inv_cancel_right]⟩

lemma conjugate_cancel {x y z : G} (hy : x*y ∈ J) (hz : z ∈ J)
    (hc : y*z = z*y) : x*z*x⁻¹ ∈ J := by
  have h := J.mul_mem (J.mul_mem hy hz) (J.inv_mem hy)
  rwa [mul_inv_rev,mul_assoc x y,hc,← mul_assoc x,← mul_assoc, mul_inv_cancel_right] at h

/-- If B has been absorbed by adjoining a commuting factor A, then
its old intersection is normal and therefore trivial. -/
theorem captured (w : Weight B n) (hn : J ≤ A.normalizer)
    (hc : Apart A B) (hb : B ≤ J ⊔ A) (h : ¬ B ≤ J) :
    J ⊓ B = ⊥ := by
  have hN : ((J ⊓ B).subgroupOf B).Normal := by
    constructor
    intro b hb' u
    obtain ⟨a,ha⟩ := lift_pair hn hb u.property
    exact ⟨conjugate_cancel ha hb'.1 (hc _ a.property _ b.property),
      B.mul_mem (B.mul_mem u.property b.property) (B.inv_mem u.property)⟩
  exact ((Subgroup.isSimpleGroup_iff.mp w.simple).2 _ inf_le_right hN).resolve_right
    (fun e => h (le_trans (le_of_eq e.symm) inf_le_left))

lemma unique_lift (ht : J ⊓ B = ⊥) {x y a : G}
    (hx : x ∈ B) (hy : y ∈ B) (h : x*a ∈ J) (k : y*a ∈ J) : x = y := by
  have q := J.mul_mem h (J.inv_mem k)
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at q
  have z : x*y⁻¹ ∈ J ⊓ B := ⟨q,B.mul_mem hx (B.inv_mem hy)⟩
  rwa [ht,mem_bot,mul_inv_eq_one] at z

variable [Finite G]

theorem surject_lift (ht : J ⊓ B = ⊥) (hn : J ≤ A.normalizer)
    (hb : B ≤ J ⊔ A) (hs : Nat.card A ≤ Nat.card B) (a : A) :
    ∃ b : B, b.val*a.val ∈ J := by
  choose f hf using fun b : B => lift_pair hn hb b.property
  have hi : Function.Injective f := by
    intro b c e
    have q := hf b
    rw [e] at q
    exact Subtype.ext (unique_lift ht b.property c.property q (hf c))
  have hcard := Nat.card_le_card_of_injective f hi
  obtain ⟨b,rfl⟩ := ((Nat.bijective_iff_injective_and_card f).mpr
    ⟨hi,le_antisymm hcard hs⟩).2 a
  exact ⟨b,hf b⟩

/-- A factor of least cardinality can absorb at most one other
coordinate. In that case the relative index pays for both. -/
theorem no_second (ht : J ⊓ B = ⊥) (hn : J ≤ A.normalizer)
    (hb : B ≤ J ⊔ A) (hs : Nat.card A ≤ Nat.card B)
    (ea : Apart A B) {m : ℕ} (w : Weight C m) (hc : C ≤ J ⊔ A) (hu : ¬ C ≤ J)
    (ha : Apart A C) (hd : Apart B C) : False := by
  have eq := captured w hn ha hc hu
  obtain ⟨x,hx,y,hy,ne⟩ := w.nonabelian
  obtain ⟨a,h⟩ := lift_pair hn hc hx
  obtain ⟨b,k⟩ := surject_lift ht hn hb hs a
  have l := J.mul_mem h (J.inv_mem k)
  rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right] at l
  obtain ⟨z,hz⟩ := lift_pair hn hc hy
  have e : b.val⁻¹ * (y*z.val) = y*z.val*b.val⁻¹ := by
    have eb := B.inv_mem b.property
    rw [← mul_assoc,hd _ eb _ hy,mul_assoc,← ea _ z.property _ eb,← mul_assoc]
  have p := conjugate_cancel l hz e
  rw [← mul_assoc x y,mul_assoc (x*y),ha _ z.property _ (C.inv_mem hx),← mul_assoc] at p
  have v := unique_lift eq (C.mul_mem (C.mul_mem hx hy) (C.inv_mem hx)) hy p hz
  exact ne ((mul_inv_eq_iff_eq_mul).mp v)

end Gross.Factors
