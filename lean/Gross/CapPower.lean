import Gross.CapBlock
import Mathlib.Tactic.Group

/-! The power map is multiplicative modulo the corresponding multiples of the derived group. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {G A : Type} [Group G] [AddCommGroup A]
    {ι : A → G} {ρ : G →* AddMonoid.End A} {d p : ℕ}

/-- An abelian normal subgroup containing all commutators. -/
structure Action (ι : A → G) (ρ : G →* AddMonoid.End A) : Prop where
  injective : Function.Injective ι
  zero : ι 0 = 1
  add : ∀ x y, ι (x+y) = ι x * ι y
  move : ∀ g a, g * ι a = ι (ρ g a) * g
  switch : ∀ g h : G, ∃ a, h*g = ι a * (g*h)

lemma Action.smul (act : Action ι ρ) (n : ℕ) (a : A) : ι (n • a) = (ι a)^n := by
  induction n with
  | zero => rw [zero_smul,act.zero,pow_zero]
  | succ n ih => rw [succ_nsmul,act.add,ih,pow_succ]

lemma iteration (u : AddMonoid.End A) (n : ℕ) (a : A) :
    series u (n+1) a = u (series u n a) + a := by
  unfold series
  rw [geom_sum_succ,AddMonoidHom.add_apply,on_mul,AddMonoid.End.one_apply]

theorem Action.collect (act : Action ι ρ) (g h : G) (w : A)
    (hw : h*g = ι w * (g*h)) (n : ℕ) :
    let v := series (double ρ g h) n (0,w)
    (g*h)^n = ι v.1 * (g^n*h^n) ∧ h*g^n = ι v.2 * (g^n*h) := by
  induction n with
  | zero => simp [series,act.zero]
  | succ n ih =>
    let v := series (double ρ g h) n (0,w)
    change (g*h)^n = ι v.1 * (g^n*h^n) ∧ h*g^n = ι v.2 * (g^n*h) at ih
    dsimp only
    rw [iteration]
    change (g*h)^(n+1) = ι ((ρ (g*h) v.1 + ρ g v.2) + 0) * (g^(n+1)*h^(n+1)) ∧
      h*g^(n+1) = ι (ρ g v.2 + w) * (g^(n+1)*h)
    constructor
    · rw [add_zero,act.add,pow_succ' (g*h),ih.1]
      calc
        _ = (g*h) * ι v.1 * (g^n*h^n) := by group
        _ = ι (ρ (g*h) v.1) * (g * (h*g^n) * h^n) := by rw [act.move];group
        _ = ι (ρ (g*h) v.1) * ((g * ι v.2) * (g^n*h) * h^n) := by rw [ih.2];group
        _ = _ := by rw [act.move g v.2,pow_succ' g,pow_succ' h];group
    · rw [pow_succ' g,← mul_assoc,hw,add_comm,act.add]
      calc
        _ = ι w * (g * (h*g^n)) := by group
        _ = ι w * ((g * ι v.2) * (g^n*h)) := by rw [ih.2];group
        _ = _ := by rw [act.move];group

theorem Action.power (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) (g h : G) (r : ℕ) :
    ∃ a : A, (g*h)^(p^r) = ι (p^r • a) * (g^(p^r)*h^(p^r)) := by
  obtain ⟨w,hw⟩ := act.switch g h
  have he := (act.collect g h w hw (p^r)).1
  obtain ⟨u,_,hu⟩ := series_unit hp hd (l.block g h) r
  rw [hu,on_smul] at he
  exact ⟨(u (0,w)).1,he⟩

end Gross.Capitulation
