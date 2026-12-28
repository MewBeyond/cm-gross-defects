import Gross.TripleAnnihilator

/-! Arbitrary prescribed commutation errors at all eight places and one plane. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}


variable (B : Data M)

def localValues (M : M4 R) (P : Norm.Coords R) (i : Four) (s : Bool) :=
  Norm.applyForm P (Norm.inertia i s) (Norm.other M i s)

def measurements (M : M4 R) (P : Norm.Coords R) := (localValues M P,P.2.1,P.2.2.1)

include B in
lemma local_injective : Injective (measurements M) := by
  intro P Q h
  have hz : Norm.test M (P+(-1:R) • Q) := by
    intro i s
    have ht : Norm.applyForm P (Norm.inertia i s) (Norm.other M i s) =
        Norm.applyForm Q (Norm.inertia i s) (Norm.other M i s) :=
      congrFun (congrFun (congrArg Prod.fst h) i) s
    rw [Norm.form_add,Norm.form_mul,ht]
    ring
  rcases P with ⟨a,X,Y,T⟩
  rcases Q with ⟨b,Z,W,U⟩
  have he : (X,Y) = (Z,W) := congrArg Prod.snd h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
  rw [neg_one_smul,← sub_eq_add_neg] at hz
  change Norm.test M (a-b,X-X,Y-Y,T-U) at hz
  rw [Norm.local_iff B] at hz
  simp only [sub_self,Data.tail,zero_smul,add_zero,sub_eq_zero] at hz
  rw [hz.1,hz.2]

include B in
theorem correct_eight [Finite R] (r : Four → Bool → R) :
    ∃ P : Norm.Coords R, localValues M P = r := by
  have ht : Bijective (measurements M) := by
    apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨local_injective B,?_⟩
    simp only [Norm.Coords,Vec,Nat.card_prod,Nat.card_fun,
      show Nat.card Four = 4 by rw [Nat.card_eq_fintype_card];decide,
      show Nat.card Bool = 2 by rw [Nat.card_eq_fintype_card];decide]
    ring
  obtain ⟨P,h⟩ := ht.2 (r,0,0)
  exact ⟨P,congrArg Prod.fst h⟩

theorem correct_nine [Finite R] (r : Four → Bool → R) (x y : Vec R) (c : R)
    (h : IsUnit (pair B 1 0 x y) ∨ IsUnit (pair B 0 1 x y)) :
    ∃ P : Norm.Coords R, localValues M P = r ∧ Norm.applyForm P (0,x) (0,y) = c := by
  obtain ⟨Q,hq⟩ := correct_eight B r
  have he : ∃ X Y, IsUnit (pair B X Y x y) := by
    rcases h with h|h
    · exact ⟨1,0,h⟩
    · exact ⟨0,1,h⟩
  obtain ⟨X,Y,hu⟩ := he
  obtain ⟨d,hd⟩ := Layer.select_scalar (b := c-Norm.applyForm Q (0,x) (0,y)) hu
  have ht : Norm.test M (Norm.pencil B X Y) := (Norm.local_iff B _ _ _ _).mpr ⟨rfl,rfl⟩
  refine ⟨Q+d • Norm.pencil B X Y,?_,?_⟩
  · rw [← hq]
    funext i s
    simp only [localValues,Norm.form_add,Norm.form_mul,ht i s,mul_zero,add_zero]
  · rw [Norm.form_add,Norm.form_mul]
    unfold pair at hd
    linear_combination -hd

end Gross.Triple
