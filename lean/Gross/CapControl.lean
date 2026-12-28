import Gross.CapPower

/-! The power subgroup on an abelian kernel is exactly the multiples. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {G A B Q : Type} [Group G] [AddCommGroup A] [AddCommGroup B] [Group Q]
    {ι : A → G} {ρ : G →* AddMonoid.End A} {d p : ℕ}

def powers (G : Type) [Group G] (n : ℕ) := Subgroup.closure (Set.range (fun g : G => g^n))

/-- Intersection of the power subgroup with an abelian kernel containing
the derived group. The condition on Q excludes torsion of the given order. -/
theorem control (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) (r : ℕ) (j : B → G) (hj : Function.Injective j)
    (ha : ∀ x y, j (x+y) = j x * j y) (hm : ∀ n : ℕ, ∀ a, j (n • a) = (j a)^n)
    (f : G →* Q) (hq : ∀ q : Q, q^(p^r) = 1 → q = 1)
    (hk : ∀ x, f x = 1 ↔ ∃ b, j b = x) (hi : ∀ a, f (ι a) = 1) (b : B) :
    j b ∈ powers G (p^r) ↔ ∃ c, p^r • c = b := by
  have pair {x y : G} (hx : ∃ a g, x = ι (p^r • a) * g^(p^r))
      (hy : ∃ a g, y = ι (p^r • a) * g^(p^r)) :
      ∃ a g, x*y = ι (p^r • a) * g^(p^r) := by
    obtain ⟨a,g,rfl⟩ := hx
    obtain ⟨c,h,rfl⟩ := hy
    obtain ⟨w,hw⟩ := act.power hp hd l g h r
    refine ⟨a + ρ (g^(p^r)) c - w,g*h,?_⟩
    have es : p^r • (a + ρ (g^(p^r)) c - w) + p^r • w =
        p^r • a + ρ (g^(p^r)) (p^r • c) := by
      rw [smul_sub,sub_add_cancel,smul_add,map_nsmul]
    rw [hw,←mul_assoc _ (ι (p^r • w)),←act.add,es,act.add]
    rw [mul_assoc _ (g^(p^r)),←mul_assoc (g^(p^r)),act.move]
    group
  constructor
  · intro hb
    have h : ∃ a g, j b = ι (p^r • a) * g^(p^r) := by
      unfold powers at hb
      generalize j b = x at hb ⊢
      induction hb using Subgroup.closure_induction with
      | mem x hx =>
        obtain ⟨v,rfl⟩ := hx
        exact ⟨0,v,by simp [act.zero]⟩
      | one => exact ⟨0,1,by simp [act.zero]⟩
      | mul _ _ _ _ ih ik => exact pair ih ik
      | inv x _ ih =>
        obtain ⟨a,g,rfl⟩ := ih
        have e : (ι (p^r • a))⁻¹ = ι (p^r • (-a)) := by
          symm
          exact eq_inv_of_mul_eq_one_left (by rw [←act.add,smul_neg,neg_add_cancel,act.zero])
        rw [mul_inv_rev,e]
        exact pair ⟨0,g⁻¹,by simp [act.zero]⟩ ⟨-a,1,by simp⟩
    obtain ⟨a,g,eg⟩ := h
    have hf : f (j b) = 1 := (hk _).mpr ⟨_,rfl⟩
    rw [eg,map_mul,hi,one_mul,map_pow] at hf
    obtain ⟨c,hc⟩ := (hk g).mp (hq _ hf)
    obtain ⟨a',ha'⟩ := (hk (ι a)).mp (hi _)
    refine ⟨a'+c,hj ?_⟩
    rw [smul_add,ha,hm,hm,hc,ha',eg,act.smul]
  rintro ⟨c,rfl⟩
  rw [hm]
  exact Subgroup.subset_closure ⟨j c,rfl⟩

end Gross.Capitulation
