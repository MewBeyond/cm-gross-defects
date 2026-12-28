import Gross.TripleCount

/-! The split case uses two independent projections. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}


lemma project_area (B : Data M) {z : R} (hz : B.pol z = 0) (x y : Vec R) :
    pair B 1 z x y = area (Norm.project B z x) (Norm.project B z y) := by
  rw [formula,Norm.one_root B hz]
  simp only [area,Norm.project,Norm.block,Norm.dot,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

abbrev S := basic true

lemma root₁ : S.pol 66 = 0 := by decide +kernel
lemma root₂ : S.pol 71 = 0 := by decide +kernel

lemma factored (a b : F) :
    pf (-b) a (S.tail (-b) a) = 62*(a+66*b)*(a+71*b) := by
  have h : pf (-b) a (S.tail (-b) a) = S.lead*a^2 - S.middle*a*b + S.constTerm*b^2 := by
    simp only [Data.lead,Data.constTerm,Data.middle,pf,Data.tail_at]
    ring
  obtain ⟨h₁,h₂,h₃⟩ := checked_coefficients true
  rw [h,show S.lead = 62 from h₁,show S.middle = 91 from h₂,show S.constTerm = 56 from h₃]
  have ha : -(91:F) = 62*(66+71) := by decide +kernel
  have hb : (56:F) = 62*66*71 := by decide +kernel
  linear_combination a*b*ha+b^2*hb

lemma split_test (x y : Vec F) : test S x y ↔
    IsUnit (area (Norm.project S 66 x) (Norm.project S 66 y)) ∧
    IsUnit (area (Norm.project S 71 x) (Norm.project S 71 y)) := by
  rw [← project_area S root₁,← project_area S root₂,linear S 1 66,linear S 1 71]
  simp only [test,one_mul,factored,IsUnit.mul_iff,
    show IsUnit (62:F) from isUnit_iff_ne_zero.mpr (by decide +kernel),true_and]

def pack (x : Vec F) := (Norm.project S 66 x,Norm.project S 71 x)

lemma project_sub (z : F) (x y : Vec F) :
    Norm.project S z (x-y) = Norm.project S z x - Norm.project S z y := by
  apply Prod.ext <;> simp only [Norm.project,Prod.fst_sub,Prod.snd_sub,Norm.dot,Pi.sub_apply] <;> ring

lemma pack_eq : Bijective pack := by
  have card : Nat.card (Vec F) = Nat.card ((F × F) × F × F) := by
    rw [Nat.card_fun,show Nat.card Four = 4 by rw [Nat.card_eq_fintype_card];decide]
    simp only [Nat.card_prod]
    ring
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at card
  apply (Fintype.bijective_iff_injective_and_card pack).mpr
  refine ⟨?_,card⟩
  intro x y h
  have hz : Norm.project S 66 (x-y) = 0 := by
    rw [project_sub,sub_eq_zero]
    exact congrArg Prod.fst h
  have ht : Norm.project S 71 (x-y) = 0 := by
    rw [project_sub,sub_eq_zero]
    exact congrArg Prod.snd h
  have hu : IsUnit ((66:F)-71) := isUnit_iff_ne_zero.mpr (by decide +kernel)
  have he := (Norm.split_pair S (fit true).leading hu root₁ root₂ 1 (-1) (x-y)).mpr
    (by rw [hz,ht,smul_zero,smul_zero];trivial)
  rw [add_neg_cancel,one_mul,neg_one_mul,← sub_eq_add_neg] at he
  have hw := Norm.contract_scale S 0 1 (66-71) (x-y)
  rw [mul_zero,mul_one] at hw
  rw [hw,show S.tail 0 1 = S.D by simp only [Data.tail,zero_smul,one_smul,zero_add],
    Norm.cross_regular _ _ _ _ (fit true).leading] at he
  exact sub_eq_zero.mp (funext fun i => unit_zero hu (congrFun he i))

def both (u : Good S) : FramePair F × FramePair F :=
  (⟨(Norm.project S 66 u.val.1,Norm.project S 66 u.val.2),((split_test _ _).mp u.2).1⟩,
   ⟨(Norm.project S 71 u.val.1,Norm.project S 71 u.val.2),((split_test _ _).mp u.2).2⟩)

lemma second_card : Nat.card (Good S) = Nat.card (FramePair F) * Nat.card (FramePair F) := by
  rw [← Nat.card_prod]
  apply Nat.card_congr
  refine Equiv.ofBijective both ⟨?_,?_⟩
  · intro x y h
    apply Subtype.ext
    exact Prod.ext (pack_eq.1 (congrArg (fun u => (u.1.val.1,u.2.val.1)) h))
      (pack_eq.1 (congrArg (fun u => (u.1.val.2,u.2.val.2)) h))
  · rintro ⟨u,v⟩
    obtain ⟨x,hx⟩ := pack_eq.2 (u.val.1,v.val.1)
    obtain ⟨y,hy⟩ := pack_eq.2 (u.val.2,v.val.2)
    have hx₁ : Norm.project S 66 x = u.val.1 := congrArg Prod.fst hx
    have hy₁ : Norm.project S 66 y = u.val.2 := congrArg Prod.fst hy
    have hx₂ : Norm.project S 71 x = v.val.1 := congrArg Prod.snd hx
    have hy₂ : Norm.project S 71 y = v.val.2 := congrArg Prod.snd hy
    have he : test S x y := by
      rw [split_test,hx₁,hx₂,hy₁,hy₂]
      exact ⟨u.2,v.2⟩
    exact ⟨⟨(x,y),he⟩,Prod.ext (Subtype.ext (Prod.ext hx₁ hy₁)) (Subtype.ext (Prod.ext hx₂ hy₂))⟩

end Gross.Triple
