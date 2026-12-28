import Gross.CapOperator
import Mathlib.Tactic.Abel

/-! Stabilization from two consecutive coinvariants in a cyclic 2-group
action, and growth of torsion under successive norm maps. -/

noncomputable section
namespace Gross.RealControl

open Gross.Capitulation
set_option autoImplicit false
set_option maxHeartbeats 580000

variable {A : Type} [AddCommGroup A] {Y : AddSubgroup A} {u : AddMonoid.End A}

/-- Surjectivity of 1 + u on Y modulo 2Y. -/
def Covers (u : AddMonoid.End A) (Y : AddSubgroup A) : Prop :=
  ∀ x ∈ Y, ∃ y ∈ Y, ∃ z ∈ Y, x = y + u y + (2:ℕ) • z

lemma square (hy : ∀ x ∈ Y, u x ∈ Y) (h : Covers u Y) : Covers (u^2) Y := by
  intro x hx
  obtain ⟨y,hy',z,hz,he⟩ := h x hx
  obtain ⟨a,ha,b,hb,hf⟩ := h y hy'
  refine ⟨a,ha,u a + b + u b + z,Y.add_mem
    (Y.add_mem (Y.add_mem (hy a ha) hb) (hy b hb)) hz,?_⟩
  rw [he,hf,pow_two,on_mul]
  simp only [two_nsmul,map_add]
  abel

lemma covers_pow (hy : ∀ x ∈ Y, u x ∈ Y) (h : Covers u Y) (j : ℕ) :
    Covers (u^(2^j)) Y ∧ ∀ x ∈ Y, (u^(2^j)) x ∈ Y := by
  induction j with
  | zero => rw [pow_zero,pow_one]; exact ⟨h,hy⟩
  | succ j ih =>
    rw [pow_succ,pow_mul]
    refine ⟨square ih.2 ih.1,?_⟩
    intro x hx
    rw [pow_two,on_mul]
    exact ih.2 _ (ih.2 x hx)

lemma vanishing {e j : ℕ} (he : ∀ x ∈ Y, 2^e • x = 0)
    (hj : u^(2^j) = 1) (hy : ∀ x ∈ Y, u x ∈ Y) (h : Covers u Y) :
    ∀ x ∈ Y, x = 0 := by
  have hs := (covers_pow hy h j).1
  rw [hj] at hs
  have hd (i : ℕ) (x : A) (hx : x ∈ Y) : ∃ y ∈ Y, x = 2^i • y := by
    induction i generalizing x with
    | zero => exact ⟨x,hx,by rw [pow_zero,one_smul]⟩
    | succ i ih =>
      obtain ⟨y,hy',z,hz,hx'⟩ := hs x hx
      obtain ⟨w,hw,hw'⟩ := ih (y+z) (Y.add_mem hy' hz)
      refine ⟨w,hw,?_⟩
      rw [pow_succ',mul_smul,← hw',smul_add,hx',AddMonoid.End.one_apply,two_nsmul,two_nsmul]
  intro x hx
  obtain ⟨y,hy',hx'⟩ := hd e x hx
  exact hx'.trans (he y hy')

/-- A quotient map with kernel the action differences. -/
def Coinvariants {B : Type} [AddCommGroup B] (u : AddMonoid.End A) (q : A →+ B) : Prop :=
  Function.Surjective q ∧ ∀ x, q x = 0 ↔ ∃ y, u y - y = x

theorem stabilize {e j : ℕ} (he : ∀ x : A, 2^e • x = 0) (hj : u^(2^j) = 1)
    (h : ∀ x : A, ∃ y, u x - x = u (u y) - y) : u = 1 := by
  let Y := (u-1).range
  have hy : ∀ x ∈ Y, u x ∈ Y := by
    rintro _ ⟨a,rfl⟩
    exact ⟨u a,show u (u a) - u a = u (u a - a) by rw [map_sub]⟩
  have cover : Covers u Y := by
    rintro _ ⟨a,rfl⟩
    obtain ⟨b,hb⟩ := h a
    refine ⟨u b-b,⟨b,rfl⟩,0,Y.zero_mem,?_⟩
    change u a - a = _
    rw [hb,smul_zero,add_zero,map_sub]
    abel
  have hz := vanishing (fun x (_ : x ∈ Y) => he x) hj hy cover
  apply AddMonoidHom.ext
  intro x
  exact sub_eq_zero.mp (hz (u x - x) ⟨x,rfl⟩)

theorem consecutive {B C : Type} [AddCommGroup B] [AddCommGroup C]
    {q : A →+ B} {q' : A →+ C} {f : C →+ B}
    {e j : ℕ} (he : ∀ x : A, 2^e • x = 0) (hj : u^(2^j) = 1)
    (hq : Coinvariants u q) (hq' : Coinvariants (u^2) q')
    (hm : ∀ x, f (q' x) = q x) (hf : Function.Injective f) :
    u = 1 ∧ Function.Bijective q := by
  have hu : u = 1 := by
    apply stabilize he hj
    intro x
    have h0 : q' (u x-x) = 0 := by
      apply hf
      rw [hm,map_zero]
      exact (hq.2 _).mpr ⟨x,rfl⟩
    obtain ⟨y,hy⟩ := (hq'.2 _).mp h0
    rw [pow_two,on_mul] at hy
    exact ⟨y,hy.symm⟩
  refine ⟨hu,?_,hq.1⟩
  intro a b hab
  obtain ⟨y,hy⟩ := (hq.2 (a-b)).mp (by rw [map_sub,hab,sub_self])
  rw [hu,AddMonoid.End.one_apply,sub_self] at hy
  exact sub_eq_zero.mp hy.symm

end Gross.RealControl
