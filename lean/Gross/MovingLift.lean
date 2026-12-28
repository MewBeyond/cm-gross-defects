import Gross.Moving
import Mathlib.Tactic.Abel

/-! Lifting from the module with injective T. Transfer an actual solution
and keep its prescribed reduction, using the fact that the T-torsion
meets the image of a sufficiently high power trivially. -/

noncomputable section
namespace Gross.Moving
open Function
open Gross.Capitulation
set_option autoImplicit false
set_option maxHeartbeats 640000

variable {A B : Type} [AddCommGroup A] [AddCommGroup B]
    {L : A →+ B} {P : AddMonoid.End A} {Q : AddMonoid.End B}

/-- The map L gives the quotient, P and Q are corresponding high powers. -/
structure Projection (L : A →+ B) (P : AddMonoid.End A) (Q : AddMonoid.End B) : Prop where
  onto : Surjective L
  compatible : ∀ x, L (P x) = Q (L x)
  injective : Injective Q
  torsion : ∀ x, L x = 0 → P x = 0

lemma Projection.zero (h : Projection L P Q) {x : A} (hx : L x = 0)
    (hp : ∃ a, x = P a) : x = 0 := by
  obtain ⟨a,rfl⟩ := hp
  rw [h.compatible] at hx
  exact h.torsion a (h.injective (by rw [hx,map_zero]))

lemma transfer (h : Projection L P Q) {w w' : AddMonoid.End A} (hc : Commute w' P)
    {x y a : A} (ha : w a = x) (hw : ∃ b, w' a - w a = P b)
    (hy : ∃ b, y-x = P b) {z : B} (hz : ∃ b, z-L a = Q b)
    (he : ∀ b, L b = z → L (w' b) = L y) :
    ∃ b, w' b = y ∧ ∃ c, b-a = P c := by
  obtain ⟨d,hd⟩ := hz
  obtain ⟨c,rfl⟩ := h.onto d
  refine ⟨P c + a,?_,c,add_sub_cancel_right _ _⟩
  apply sub_eq_zero.mp
  apply h.zero
  · rw [map_sub,he,sub_self]
    rw [map_add,h.compatible,← hd,sub_add_cancel]
  · obtain ⟨e,he'⟩ := hw
    obtain ⟨f,hf⟩ := hy
    have h1 : w' (P c) = P (w' c) := DFunLike.congr_fun hc.eq c
    refine ⟨w' c+e-f,?_⟩
    rw [map_add,h1,map_sub,map_add,←he',←hf,ha]
    abel

def Changes {D : Type} [AddCommGroup D] (T : AddMonoid.End D) (x : ℕ → D) : Prop :=
  ∃ i : ℕ, ∀ n ≥ i, ∀ m ≥ i, ∃ a, x n - x m = T a

def ConstantImages {D E : Type} [AddCommGroup D] (g : D → E)
    (w : ℕ → AddMonoid.End D) (f : ℕ → D) : Prop :=
  ∃ j : ℕ, ∀ m ≥ j, ∀ n ≥ j, ∀ x, w m x = f m → ∃ y, w n y = f n ∧ g y = g x

theorem stable {E : Type} {g : A → E} (h : Projection L P Q)
    (hg : ∀ x y, (∃ d, x-y = P d) → g x = g y)
    (w : ℕ → AddMonoid.End A) (v : ℕ → AddMonoid.End B)
    (hc : ∀ n, Commute (w n) P)
    (hw : ∃ i : ℕ, ∀ n ≥ i, ∀ m ≥ i, ∀ x, ∃ a, w n x - w m x = P a)
    (hl : ∀ n x, L (w n x) = v n (L x))
    (hi : ∀ n, Injective ⇑(v n))
    (f : ℕ → A) (hf : Changes P f)
    (ht : (∀ j : ℕ, ∃ n ≥ j, ∃ y, v n y = L (f n)) →
      ∃ b : ℕ → B, Changes Q b ∧ ∀ n, v n (b n) = L (f n)) :
    ConstantImages g w f := by
  by_cases hs : ∀ j : ℕ, ∃ n ≥ j, ∃ y, v n y = L (f n)
  · obtain ⟨b,⟨i,hb⟩,ha⟩ := ht hs
    obtain ⟨j,hj⟩ := hw
    obtain ⟨k,hk⟩ := hf
    refine ⟨max (max i j) k,?_⟩
    intro m hm n hn x hx
    have he : b m = L x := hi m (by rw [ha,← hl,hx])
    obtain ⟨y,hy,hd⟩ := transfer h (hc n) hx
      (hj n (by omega) m (by omega) x) (hk n (by omega) m (by omega))
      (z := b n) (by rw [←he]; exact hb n (by omega) m (by omega))
      (by intro a ha'; rw [hl,ha',ha])
    exact ⟨y,hy,hg y x hd⟩
  push_neg at hs
  obtain ⟨j,hj⟩ := hs
  refine ⟨j,?_⟩
  intro m hm n hn x hx
  exact (hj m hm (L x) (by rw [←hl,hx])).elim

end Gross.Moving
