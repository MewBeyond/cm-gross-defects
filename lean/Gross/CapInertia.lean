import Gross.CapPower

/-! Exponent bound from generators with controlled inertia. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {G A : Type} [Group G] [AddCommGroup A]
    {ι : A → G} {ρ : G →* AddMonoid.End A} {d p : ℕ}

lemma Action.pass (act : Action ι ρ) {g h : G} {w : A}
    (hw : g*h = ι w * (h*g)) (n : ℕ) :
    g^n*h = ι (series (ρ g) n w) * (h*g^n) := by
  induction n with
  | zero => simp [series,act.zero]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,←mul_assoc,act.move,iteration,act.add]
    rw [mul_assoc _ g (h*g^n),←mul_assoc g h (g^n),hw]
    group

/-- If the n-th power of g is trivial, the same holds on its commutators. -/
theorem Action.kill (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) {g h : G} {w : A} (hw : g*h = ι w * (h*g))
    {r : ℕ} (hg : g^(p^r) = 1) : p^r • w = 0 := by
  have he := act.pass hw (p^r)
  rw [hg,one_mul,mul_one] at he
  have hz := (sum_kernel hp hd (pow_eq_zero_of_le (Nat.le_succ d) (l.nil g)) r w)
  apply hz.mp
  apply act.injective
  rw [act.zero]
  exact mul_right_cancel (he.symm.trans (one_mul h).symm)

def CommutesAt (ι : A → G) (n : ℕ) (h g : G) :=
  ∃ w, g*h = ι w * (h*g) ∧ n • w = 0

lemma Action.all_commute (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) (S : Set G) (gen : Subgroup.closure S = ⊤) (r : ℕ)
    (kill : ∀ g ∈ S, g^(p^r) = 1) (h g : G) : CommutesAt ι (p^r) h g := by
  have hg : g ∈ Subgroup.closure S := by rw [gen];exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨w,hw⟩ := act.switch h x
    exact ⟨w,hw,act.kill hp hd l hw (kill _ hx)⟩
  | one => exact ⟨0,by simp [act.zero],by simp⟩
  | mul x y _ _ ih ik =>
    obtain ⟨v,hv,ev⟩ := ih
    obtain ⟨w,hw,ew⟩ := ik
    refine ⟨ρ x w + v,?_,by rw [smul_add,←map_nsmul,ew,ev,map_zero,add_zero]⟩
    rw [mul_assoc x y,hw,←mul_assoc,act.move,act.add]
    rw [mul_assoc _ x (h*y),←mul_assoc x h y,hv]
    group
  | inv x _ ih =>
    obtain ⟨v,hv,ev⟩ := ih
    refine ⟨ρ x⁻¹ (-v),?_,by rw [←map_nsmul,smul_neg,ev,neg_zero,map_zero]⟩
    have hi : ι (-v) = (ι v)⁻¹ :=
      eq_inv_of_mul_eq_one_left (by rw [←act.add,neg_add_cancel,act.zero])
    have hm : ι (ρ x⁻¹ (-v)) = x⁻¹ * (ι v)⁻¹ * x := by
      rw [←hi,act.move]
      group
    rw [hm]
    apply mul_left_cancel (a := x)
    rw [←mul_assoc x x⁻¹,mul_inv_cancel,one_mul]
    calc
      _ = (ι v)⁻¹ * (x*h) * x⁻¹ := by rw [hv];group
      _ = _ := by group

theorem Action.exponent (act : Action ι ρ) (hp : p.Prime) (hd : d+1 < p)
    (l : Lower ρ d) (S : Set G) (gen : Subgroup.closure S = ⊤) (r : ℕ)
    (kill : ∀ g ∈ S, g^(p^r) = 1) (g : G) : g^(p^r) = 1 := by
  have hh : ∀ x y : G, (x*y)^(p^r) = x^(p^r)*y^(p^r) := by
    intro x y
    obtain ⟨w,hw,ew⟩ := act.all_commute hp hd l S gen r kill x y
    have he := (act.collect x y w hw (p^r)).1
    obtain ⟨u,_,hu⟩ := series_unit hp hd (l.block x y) r
    have hz : p^r • ((0,w) : A × A) = 0 := Prod.ext (smul_zero (p^r) : p^r • (0:A) = 0) ew
    rw [hu,on_smul,← map_nsmul,hz,map_zero,Prod.fst_zero,act.zero,one_mul] at he
    exact he
  have hg : g ∈ Subgroup.closure S := by rw [gen];exact Subgroup.mem_top _
  induction hg using Subgroup.closure_induction with
  | mem x hx => exact kill x hx
  | one => rw [one_pow]
  | mul x y _ _ ih ik => rw [hh,ih,ik,one_mul]
  | inv x _ ih => rw [inv_pow,ih,inv_one]

end Gross.Capitulation
