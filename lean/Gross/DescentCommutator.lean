import Gross.LayerAction
import Gross.LayerPrimal
import Mathlib.GroupTheory.Commutator.Basic

/-! Commutators in an arbitrary extension of a finite cyclic group by an abelian group. -/

noncomputable section
namespace Gross.Descent

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

open Function Module Frame Layer
open scoped Twin

variable {G A P W : Type} [Group G] [AddCommGroup A] [Group P] [AddCommGroup W]
  [DistribMulAction G A]

/-- The element s lifts a generator of the cyclic quotient. The map j is
the restriction of abelianization, with values in an abelian group W. -/
def FromCyclic (g : G) (j : A →+ W) : Prop :=
  ∃ (P : Type) (_ : Group P) (ι : A → P) (s : P),
    Injective ι ∧ ι 0 = 1 ∧ (∀ x y, ι (x+y) = ι x * ι y) ∧
    (∀ z, ∃ (a : A) (n : ℕ), z = ι a * s^n) ∧
    (∀ x, s * ι x = ι (g • x) * s) ∧
    (∀ x, j x = 0 ↔ ι x ∈ commutator P)

variable (g : G) (s : P) (ι : A → P)
  (hι : ∀ x y, ι (x+y) = ι x * ι y)
  (hs : ∀ x, s * ι x = ι (g • x) * s)

include hs in
lemma by_power (n : ℕ) (a : A) :
    ∃ u ∈ (displacement A g).range, s^n * ι a = ι (a+u) * s^n := by
  induction n with
  | zero => exact ⟨0,AddSubgroup.zero_mem _,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,he⟩ := ih
    let v := g • (a+u) - (a+u)
    have hv : v ∈ (displacement A g).range := ⟨a+u,rfl⟩
    have hz : a+(u+v) = g • (a+u) := by
      dsimp [v]
      rw [← add_assoc,add_comm,sub_add_cancel]
    exact ⟨u+v,AddSubgroup.add_mem _ hu hv,by
      rw [pow_succ',mul_assoc,he,← mul_assoc,hs,hz,mul_assoc]⟩

include hι hs in
lemma swap (a b : A) (m n : ℕ) :
    ∃ u ∈ (displacement A g).range,
      ι u = ⁅ι a * s^m, ι b * s^n⁆ := by
  obtain ⟨u,hu,he⟩ := by_power g s ι hs m b
  obtain ⟨v,hv,hf⟩ := by_power g s ι hs n a
  refine ⟨u-v,AddSubgroup.sub_mem _ hu hv,?_⟩
  rw [commutatorElement_def,mul_assoc (_ * _ * _) _ _,← mul_inv_rev]
  symm
  apply mul_inv_eq_iff_eq_mul.mpr
  have aux (x y w : A) (k l : ℕ) (h : s^k * ι y = ι (y+w) * s^k) :
      ι x * s^k * (ι y * s^l) = ι (x+(y+w)) * s^(k+l) := by
    rw [pow_add,hι,← mul_assoc,mul_assoc (ι x),h]
    simp only [mul_assoc]
  rw [aux _ _ _ _ n he,aux _ _ _ _ m hf,← mul_assoc,← hι,add_comm n m,
      show u-v+(b+(a+v)) = a+(b+u) by abel]

lemma inv_image (h0 : ι 0 = 1) (hadd : ∀ x y, ι (x+y) = ι x * ι y)
    (x : A) : ι (-x) = (ι x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← hadd,neg_add_cancel,h0]

theorem derived (j : A →+ W) (h : FromCyclic g j) :
    j.ker = (displacement A g).range := by
  obtain ⟨P,hP,ι,s,hi,h0,ha,hgen,hact,hj⟩ := h
  letI := hP
  let N : Subgroup P :=
    { carrier := {z | ∃ u ∈ (displacement A g).range, ι u = z}
      one_mem' := ⟨0,AddSubgroup.zero_mem _,h0⟩
      mul_mem' := by
        rintro _ _ ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
        exact ⟨u+v,AddSubgroup.add_mem _ hu hv,ha _ _⟩
      inv_mem' := by
        rintro _ ⟨u,hu,rfl⟩
        exact ⟨-u,AddSubgroup.neg_mem _ hu,inv_image ι h0 ha u⟩ }
  have hl : commutator P ≤ N := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    obtain ⟨a,m,rfl⟩ := hgen x
    obtain ⟨b,n,rfl⟩ := hgen y
    exact swap g s ι ha hact a b m n
  ext a
  rw [AddMonoidHom.mem_ker,hj]
  constructor
  · intro ht
    obtain ⟨u,hu,he⟩ := hl ht
    exact hi he ▸ hu
  rintro ⟨x,rfl⟩
  have he : ι (g • x - x) = ⁅s,ι x⁆ := by
    rw [sub_eq_add_neg,ha,inv_image ι h0 ha,commutatorElement_def,hact,
      mul_assoc (ι (g • x)) s (s⁻¹),mul_inv_cancel,mul_one]
  change ι (g • x - x) ∈ commutator P
  rw [he]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

end Gross.Descent
