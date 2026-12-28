import Gross.CapOperator

/-! Separation for the varying operator on the quotient by the finite
T-torsion. Here u = sigma - 1, and v n = z^(p^n) - 1. -/

noncomputable section
namespace Gross.Moving

open Gross.Capitulation
open Function
set_option autoImplicit false

variable {A : Type} [AddCommGroup A]
    {u T w : AddMonoid.End A} {v : ℕ → AddMonoid.End A}
    {m : ℕ}

/-- The product (1 + v)(1 + u) minus one. -/
def op (u w : AddMonoid.End A) : AddMonoid.End A :=
  w + (1 + w) * u

lemma on_zero {x : A} (h : u x = 0) : op u w x = w x := by
  rw [op,AddMonoidHom.add_apply,on_mul,h,map_zero,add_zero]

lemma exchange (hw : Commute u w) (j : ℕ) (x : A) :
    (u^j) (op u w x) = op u w ((u^j) x) := by
  have c : Commute u (op u w) := hw.add_right
    (((Commute.one_right u).add_right hw).mul_right (Commute.refl u))
  exact DFunLike.congr_fun (c.pow_left j).eq x

lemma inject {x : A} (hw : Commute u w) (hi : Injective w)
    (hx : op u w x = 0) (hm : (u^m) x = 0) : x = 0 := by
  induction m with
  | zero => rwa [pow_zero,AddMonoid.End.one_apply] at hm
  | succ j ih =>
    apply ih
    rw [pow_succ',on_mul] at hm
    apply hi
    rw [map_zero,← on_zero hm,← exchange hw,hx,map_zero]

theorem injective (hw : Commute u w) (hi : Injective w) (hm : u^m = 0) :
    Injective (op u w) := by
  intro x y h
  apply sub_eq_zero.mp
  exact inject hw hi (by rw [map_sub,h,sub_self]) (m := m)
    (by rw [hm,AddMonoidHom.zero_apply])

/-- A fixed vector in arbitrarily small images is zero. -/
def Separates (v : ℕ → AddMonoid.End A) : Prop :=
  ∀ x : A, (∀ i : ℕ, ∃ n ≥ i, ∃ y : A, v n y = x) → x = 0

lemma descend (hc : ∀ n, Commute u (v n)) (hi : ∀ n, Injective (v n))
    (hs : Separates v) (x : A)
    (h : ∀ i : ℕ, ∃ n ≥ i, ∃ y : A, op u (v n) y = x ∧ (u^m) y = 0) :
    x = 0 := by
  induction m with
  | zero =>
    obtain ⟨n,_,y,he,hy⟩ := h 0
    rw [pow_zero,AddMonoid.End.one_apply] at hy
    rw [← he,hy,map_zero]
  | succ j ih =>
    have hx : (u^j) x = 0 := by
      apply hs
      intro i
      obtain ⟨n,hn,y,he,hy⟩ := h i
      rw [pow_succ',on_mul] at hy
      exact ⟨n,hn,(u^j) y,by rw [← on_zero hy,← exchange (hc n),he]⟩
    apply ih
    intro i
    obtain ⟨n,hn,y,he,hy⟩ := h i
    refine ⟨n,hn,y,he,?_⟩
    rw [pow_succ',on_mul] at hy
    apply hi n
    rw [map_zero,← on_zero hy,← exchange (hc n),he,hx]

theorem separation (hc : ∀ n, Commute u (v n)) (hi : ∀ n, Injective (v n))
    (hs : Separates v) (hm : u^m = 0) :
    Separates (fun n => op u (v n)) := by
  intro x h
  apply descend hc hi hs x (m := m)
  intro i
  obtain ⟨n,hn,y,he⟩ := h i
  exact ⟨n,hn,y,he,by rw [hm,AddMonoidHom.zero_apply]⟩

/-- Evaluating the remainder after polynomial division by sigma Z - 1.
The input q + T (s n) is Q(z^N), with q = Q(1). -/
theorem test (hc : ∀ n, Commute u (v n)) (hi : ∀ n, Injective (v n))
    (hs : Separates v) (hm : u^m = 0)
    (ht : Injective T) (htc : ∀ n, Commute T (op u (v n)))
    (x q : A) (s f : ℕ → A)
    (he : ∀ n, T (f n) = x + op u (v n) (q + T (s n))) :
    (∀ i : ℕ, ∃ n ≥ i, ∃ y, op u (v n) y = f n) ↔
      x = 0 ∧ ∃ b, T b = q ∧ ∀ n, op u (v n) (b + s n) = f n := by
  have commute (n : ℕ) (y : A) :
      T (op u (v n) y) = op u (v n) (T y) := DFunLike.congr_fun (htc n).eq y
  constructor
  · intro h
    have hx : x = 0 := by
      apply separation hc hi hs hm
      intro i
      obtain ⟨n,hn,y,hy⟩ := h i
      refine ⟨n,hn,T y - (q + T (s n)),?_⟩
      rw [map_sub,← commute,hy,he,add_sub_cancel_right]
    obtain ⟨n,_,y,hy⟩ := h 0
    have hq : T (y-s n) = q := by
      rw [map_sub]
      apply sub_eq_iff_eq_add.mpr
      apply injective (hc n) (hi n) hm
      rw [← commute,hy,he,hx,zero_add]
    refine ⟨hx,y-s n,hq,?_⟩
    intro j
    apply ht
    rw [commute,map_add,hq,he,hx,zero_add]
  · rintro ⟨_,b,_,hb⟩ i
    exact ⟨i,le_rfl,b+s i,hb i⟩

end Gross.Moving
