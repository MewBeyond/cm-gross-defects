import Gross.TripleFirst

/-! Fibre counts for nondegenerate alternating maps to one or two coordinates. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

variable {U V : Type} [AddCommGroup U] [AddCommGroup V] [Fintype U] [Fintype V]

lemma nonzero_count (f : U →+ V) (h : Surjective f) :
    Nat.card {y // f y ≠ 0} = Nat.card U - Nat.card U / Nat.card V := by
  have he : f.ker.index = Nat.card V :=
    Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f h).toEquiv
  have hm : Nat.card U / Nat.card V = Nat.card f.ker := by
    have h' : Nat.card f.ker * Nat.card V = Nat.card U := he ▸ f.ker.card_mul_index
    rw [← h',Nat.mul_div_cancel _ Nat.card_pos]
  rw [hm]
  change Nat.card {y // ¬f y = 0} = Nat.card U - Nat.card {y // f y = 0}
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl]

lemma count (P : U → U → Prop) (g : U → U →+ V)
    (h : ∀ x y, P x y ↔ g x y ≠ 0)
    (ha : ∀ y, g 0 y = 0) (hb : ∀ x ≠ 0, Surjective (g x)) :
    Nat.card {t : U × U // P t.1 t.2} =
    (Nat.card U - 1)*(Nat.card U - Nat.card U / Nat.card V) := by
  let f : {t : U × U // P t.1 t.2} → {x : U // x ≠ 0} :=
    fun t => ⟨t.val.1,fun e => (h _ _).mp t.2 (by rw [e,ha])⟩
  have hc (x : {x : U // x ≠ 0}) :
      Nat.card {t // f t = x} = Nat.card U - Nat.card U / Nat.card V := by
    rw [← nonzero_count _ (hb _ x.2)]
    symm
    apply Nat.card_congr
    let i : {y // g x.val y ≠ 0} → {t // f t = x} := fun y =>
      ⟨⟨(x.val,y.val),(h _ _).mpr y.2⟩,Subtype.ext rfl⟩
    refine Equiv.ofBijective i ⟨fun _ _ e =>
      Subtype.ext (congrArg (fun t => t.val.val.2) e),?_⟩
    rintro ⟨⟨⟨a,b⟩,hp⟩,e⟩
    have he : a = x.val := congrArg Subtype.val e
    subst a
    exact ⟨⟨b,(h _ _).mp hp⟩,Subtype.ext (Subtype.ext rfl)⟩
  have he : Fintype.card {x : U // x ≠ 0} = Nat.card U - 1 := by
    rw [Nat.card_eq_fintype_card]
    simp
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv f).symm,Nat.card_sigma]
  simp only [hc,Finset.sum_const,Finset.card_univ,smul_eq_mul,he]

def detMap (x : F × F) : (F × F) →+ F where
  toFun y := area x y
  map_zero' := by simp [area]
  map_add' a b := by simp only [area,Prod.fst_add,Prod.snd_add]; ring

lemma zip_onto (x : F × F) (hx : x ≠ 0) : Surjective (detMap x) := by
  intro u
  by_cases h : x.1 = 0
  · have h' : x.2 ≠ 0 := fun e => hx (Prod.ext h e)
    obtain ⟨c,hc⟩ := Layer.select_scalar (b := u) (isUnit_iff_ne_zero.mpr h')
    exact ⟨(-c,0),show x.1*0 - x.2*(-c) = u by rw [hc]; ring⟩
  obtain ⟨c,hc⟩ := Layer.select_scalar (b := u) (isUnit_iff_ne_zero.mpr h)
  exact ⟨(0,c),show x.1*c-x.2*0 = u by rw [hc];ring⟩

lemma gl_card : Nat.card (FramePair F) = (101^2-1)*(101^2-101) := by
  have h := count (fun x y => IsUnit (area x y)) detMap
    (fun _ _ => isUnit_iff_ne_zero) (fun _ => by simp [detMap,area]) zip_onto
  rw [Nat.card_prod,Nat.card_zmod] at h
  exact h

def residue : ResidueMap F F := ⟨RingHom.id _,fun h => isUnit_iff_ne_zero.mpr h⟩

lemma fit (s : Bool) : Fits residue s (basic s) := ⟨rfl,rfl⟩

lemma first_card : Nat.card (Good (basic false)) = (101^4-1)*(101^4-101^2) := by
  let D := basic false
  have h := count (test D) (fun x => (detect D x).toAddMonoidHom)
    (first_detect D (fit false)) (fun y => by
      apply Prod.ext
      · exact (skew D 1 0 0 y).trans (by rw [show pair D 1 0 y 0 = 0 from map_zero (eval D 1 0 y),neg_zero];rfl)
      · exact (skew D 0 1 0 y).trans (by rw [show pair D 0 1 y 0 = 0 from map_zero (eval D 0 1 y),neg_zero];rfl)) (fun _ hx => detect_onto D (fit false) hx)
  rw [Nat.card_fun,show Nat.card Four = 4 by rw [Nat.card_eq_fintype_card]; decide,
    Nat.card_prod,Nat.card_zmod] at h
  exact h

end Gross.Triple
