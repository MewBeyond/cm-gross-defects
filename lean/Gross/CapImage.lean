import Gross.CapLift
import Gross.CapCycle

/-! A primitive commutator and the exponent of the transfer image. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {G A Q : Type} [Group G] [AddCommGroup A] [Group Q]
    {ι : A → G} {ρ : G →* AddMonoid.End A} {d p : ℕ}


theorem Action.multiple_vanish (act : Action ι ρ) (l : Lower ρ d) {U : Subgroup G}
    {x : G} (prim : Primitive ι U x) (n : ℕ)
    (hy : ∀ y ∈ U, Multiple ι n y) (a : A) : n • a = 0 := by
  have hs (w : A) : ∃ v, n • w = (ρ x - 1) (n • v) := by
    obtain ⟨y,hu,he,hc⟩ := prim w
    obtain ⟨v,hv⟩ := hy y hu
    have eq := act.central he hc n
    rw [hv,act.move,←mul_assoc,←act.add] at eq
    have ex := act.injective (mul_right_cancel eq)
    exact ⟨v,by rw [AddMonoidHom.sub_apply,AddMonoid.End.one_apply,ex,add_sub_cancel_right]⟩
  have h (j : ℕ) : ∃ v, n • a = ((ρ x-1)^j) (n • v) := by
    induction j with
    | zero => exact ⟨a,by rw [pow_zero,AddMonoid.End.one_apply]⟩
    | succ j ih =>
      obtain ⟨w,hw⟩ := ih
      obtain ⟨v,hv⟩ := hs w
      exact ⟨v,by rw [hw,hv,pow_succ,on_mul]⟩
  obtain ⟨v,hv⟩ := h d
  rw [l.nil x] at hv
  exact hv

/-- Detect every exponent bound on transfer in the projected group. -/
theorem Action.image_test (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) (f : G →* Q) (hk : ∀ x, f x = 1 → ∃ a, x = ι a)
    (hl : ∀ r : ℕ, TorsionLift f (p^r)) (U : Subgroup G)
    (x : G) (prim : Primitive ι U x) (m j : ℕ) :
    (∀ g ∈ U, (g^(p^m))^(p^j) = 1) ↔
      ∀ g ∈ U, ((f g)^(p^m))^(p^j) = 1 := by
  constructor
  · intro h g hg
    rw [←map_pow,←map_pow,h g hg,map_one]
  intro h
  have step (g : G) (hg : g ∈ U) : Multiple ι (p^(m+j)) g := by
    apply act.lift hp hd l f hk _ (hl _)
    rw [pow_add,pow_mul]
    exact h g hg
  intro g hg
  obtain ⟨a,ha⟩ := step g hg
  rw [←pow_mul,←pow_add,ha,act.multiple_vanish l prim _ step,act.zero]


/-- For each cyclic generator in the projection, correct its lift by
an element of the derived group before taking the transfer. -/
theorem Action.corrected (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) (f : G →* Q) (hk : ∀ x, f x = 1 ↔ ∃ a, x = ι a)
    (hl : ∀ r : ℕ, TorsionLift f (p^r)) (U : Subgroup G)
    (m : ℕ) (hu : ∀ a, ι a ∈ U) (hc : ∀ g ∈ U, ∀ a, g^(p^m) * ι a = ι a * g^(p^m))
    {g : G} (hg : g ∈ U) (j : ℕ) (hj : ((f g)^(p^m))^(p^j) = 1) :
    ∃ a, f (g^(p^m) * ι (p^m • a)) = (f g)^(p^m) ∧
      (g^(p^m) * ι (p^m • a))^(p^j) = 1 ∧ ι a ∈ U := by
  rw [←pow_mul,←pow_add] at hj
  obtain ⟨a,ha⟩ := act.lift hp hd l f (fun x => (hk x).mp) _ (hl _) hj
  refine ⟨-a,?_,?_,hu _⟩
  · rw [map_mul,map_pow,(hk _).mpr ⟨_,rfl⟩,mul_one]
  have c : Commute (g^(p^m)) (ι (p^m • (-a))) := hc g hg _
  rw [c.mul_pow,←pow_mul,←pow_add,ha,←act.smul,smul_smul,Nat.mul_comm (p^j),
      ←pow_add,smul_neg,←act.add,add_neg_cancel,act.zero]

end Gross.Capitulation
