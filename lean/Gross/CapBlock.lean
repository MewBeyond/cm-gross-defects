import Gross.CapOperator

/-! Nilpotence on triangular pairs for the error in a group power. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {G A : Type} [Group G] [AddCommGroup A] {d : ℕ}

/-- One filtration controls every group element, on the same abelian group.
The last step is indexed by d. -/
structure Lower (ρ : G →* AddMonoid.End A) (d : ℕ) : Prop where
  filtration : ∃ F : ℕ → AddSubgroup A, (∀ x, x ∈ F 0) ∧ (∀ x ∈ F d, x = 0) ∧
    (∀ i, F (i+1) ≤ F i) ∧
    ∀ i (g : G) (x : A), x ∈ F i → ρ g x - x ∈ F (i+1)

variable {ρ : G →* AddMonoid.End A}

lemma Lower.nil (l : Lower ρ d) (g : G) : (ρ g-1)^d = 0 := by
  obtain ⟨F,h0,hd,_,step⟩ := l.filtration
  apply AddMonoidHom.ext
  intro x
  have h (i : ℕ) : ((ρ g-1)^i) x ∈ F i := by
    induction i with
    | zero => exact h0 _
    | succ i ih =>
      rw [pow_succ',on_mul,AddMonoidHom.sub_apply,AddMonoid.End.one_apply]
      exact step i g _ ih
  exact hd _ (h d)

def double (ρ : G →* AddMonoid.End A) (g h : G) : AddMonoid.End (A × A) where
  toFun := fun x => (ρ (g*h) x.1 + ρ g x.2,ρ g x.2)
  map_zero' := by simp
  map_add' := by intro a b; simp; exact add_add_add_comm _ _ _ _

lemma Lower.block (l : Lower ρ d) (g h : G) : (double ρ g h - 1)^(d+1) = 0 := by
  obtain ⟨F,h0,hd,mono,step⟩ := l.filtration
  apply AddMonoidHom.ext
  intro x
  let z (i : ℕ) := ((double ρ g h - 1)^i) x
  have hz (i : ℕ) : z (i+1) =
      (ρ (g*h) (z i).1 + ρ g (z i).2 - (z i).1,ρ g (z i).2 - (z i).2) := by
    unfold z
    rw [pow_succ',on_mul]
    rfl
  have hy (i : ℕ) : (z i).2 ∈ F i := by
    induction i with
    | zero => exact h0 _
    | succ i ih =>
      rw [hz]
      exact step i g _ ih
  have hx (i : ℕ) : (z (i+1)).1 ∈ F i := by
    induction i with
    | zero => exact h0 _
    | succ i ih =>
      rw [hz (i+1)]
      change ρ (g*h) (z (i+1)).1 + ρ g (z (i+1)).2 - (z (i+1)).1 ∈ F (i+1)
      rw [add_sub_right_comm]
      exact (F _).add_mem (step i (g*h) _ ih)
        (by
          have a := (F _).add_mem (mono (i+1) (step _ g _ (hy (i+1)))) (hy (i+1))
          rw [sub_add_cancel] at a
          exact a)
  exact Prod.ext (hd _ (hx d)) (hd _ (mono d (hy (d+1))))

end Gross.Capitulation
