import Gross.DescentImage

/-! The two regulators and the groups in an arbitrary cyclic realization. -/

noncomputable section
namespace Gross.Descent

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

open Function Module Frame Layer
open scoped Twin

variable {n : ℕ} {G : Type} [Group G] (g : G)
  (A : Set (Point (Coeff n)) → Type) [∀ S, AddCommGroup (A S)]
  [∀ S, DistribMulAction G (A S)]

def Presented (M : M4 (Coeff n)) : Prop :=
  ∀ x : Point (Coeff n), Primitive x →
    (∃ m : ℕ, Nat.card (A (Layer.orbit x)) = 101^m) ∧
      Realizes M x g (A (Layer.orbit x))

abbrev Top :=
  {S : Set (Point (Coeff n)) // ∃ x, Primitive x ∧
    Nat.card (classesOf (A S) g) = 101^(n+1) ∧ S = Layer.orbit x}

variable [∀ S, Finite (A S)]

lemma transfer (hG : IsPGroup 101 G) {M : M4 (Coeff n)}
    (h : Presented g A M) (x : Point (Coeff n)) (hx : Primitive x)
    (hc : IsAddCyclic (Coin M x)) :
    IsAddCyclic (classesOf (A (Layer.orbit x)) g) ∧
    Nat.card (classesOf (A (Layer.orbit x)) g) = Nat.card (Coin M x) ∧
    ∃ a : A (Layer.orbit x), AddSubgroup.closure (MulAction.orbit G a) = ⊤ := by
  obtain ⟨⟨m,hm⟩,he⟩ := h x hx
  obtain ⟨e⟩ := identify _ _ g he
  letI := hc
  have hh := isAddCyclic_of_injective e.toAddMonoidHom e.injective
  exact ⟨hh,Nat.card_congr e.toEquiv,generate hG hm g hh⟩

omit [∀ S, Finite (A S)] in
lemma cardinal {M : M4 (Coeff n)} (h : Presented g A M) :
    Nat.card (Top g A) = Nat.card (Full M) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro S
  constructor
  · rintro ⟨x,hx,hu,rfl⟩
    obtain ⟨e⟩ := identify _ _ g (h x hx).2
    exact ⟨x,hx,(Nat.card_congr e.toEquiv).symm.trans hu,rfl⟩
  rintro ⟨x,hx,hu,rfl⟩
  obtain ⟨e⟩ := identify _ _ g (h x hx).2
  exact ⟨x,hx,(Nat.card_congr e.toEquiv).trans hu,rfl⟩

theorem class_first :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
    ∀ (n : ℕ) (G : Type) [Group G] (g : G)
      (A : Set (Point (Coeff n)) → Type) [∀ S, AddCommGroup (A S)]
      [∀ S, DistribMulAction G (A S)] [∀ S, Finite (A S)],
      IsPGroup 101 G → Presented g A (reduction M n) →
        ∀ x : Point (Coeff n), Primitive x → Subsingleton (A (Layer.orbit x)) := by
  obtain ⟨M,hm,h⟩ := vanishing
  refine ⟨M,hm,?_⟩
  intro n G h₁ g A h₂ h₃ h₄ hG hp x hx
  obtain ⟨⟨m,hn⟩,he⟩ := hp x hx
  obtain ⟨e⟩ := identify _ _ g he
  apply detect_zero hG hn g
  exact ⟨fun a b => e.injective ((h n x hx).elim _ _)⟩

theorem class_second :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
    ∀ (n : ℕ) (G : Type) [Group G] (g : G)
      (A : Set (Point (Coeff n)) → Type) [∀ S, AddCommGroup (A S)]
      [∀ S, DistribMulAction G (A S)] [∀ S, Finite (A S)],
      IsPGroup 101 G → Presented g A (reduction M n) →
        (∀ x : Point (Coeff n), Primitive x →
          IsAddCyclic (classesOf (A (Layer.orbit x)) g) ∧
          Nat.card (classesOf (A (Layer.orbit x)) g) ≤ 101^(n+1) ∧
          ∃ a : A (Layer.orbit x), AddSubgroup.closure (MulAction.orbit G a) = ⊤) ∧
        Nat.card (Top g A) = 196*101^n := by
  obtain ⟨M,hm,h⟩ := enumerated
  refine ⟨M,hm,?_⟩
  intro n G h₁ g A h₂ h₃ h₄ hG hp
  refine ⟨fun x hx => ?_,(cardinal g A hp).trans (h n).2⟩
  obtain ⟨hc,hu⟩ := (h n).1 x hx
  obtain ⟨ha,hb,hd⟩ := transfer g A hG hp x hx hc
  exact ⟨ha,hb.trans_le hu,hd⟩

end Gross.Descent
