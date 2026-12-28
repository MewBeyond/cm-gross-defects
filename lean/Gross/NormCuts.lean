import Gross.NormDepth

/-! Sizes of the fixed quotients and comparison with arbitrary kernels. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

def fieldDegree (N : Submodule R (Point R)) := N.toAddSubgroup.index

lemma compare [Finite R] {L N : Submodule R (Point R)} (h : L ≤ N) :
    fieldDegree N ≤ fieldDegree L ∧ (fieldDegree L ≤ fieldDegree N → L = N) := by
  have hi : L.toAddSubgroup ≤ N.toAddSubgroup := h
  have he := L.toAddSubgroup.card_mul_index.trans N.toAddSubgroup.card_mul_index.symm
  constructor
  · apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := L))
    exact (Nat.mul_le_mul_right _ (AddSubgroup.card_le_of_le hi)).trans he.ge
  · intro h'
    have hle : Nat.card N.toAddSubgroup ≤ Nat.card L.toAddSubgroup := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < fieldDegree L from Nat.card_pos
        (α := Point R ⧸ L.toAddSubgroup))
      exact (Nat.mul_le_mul_left _ h').trans he.ge
    exact SetLike.ext fun x => show x ∈ L.toAddSubgroup ↔ x ∈ N.toAddSubgroup by
      rw [AddSubgroup.eq_of_le_of_card_ge hi hle]

variable {n k : ℕ}
variable (h : k ≤ n+1)

def cut {A : Type} [AddCommGroup A] (g : Point (Coeff n) →+ A)
    (h : ∀ (c : Coeff n) w, g w = 0 → g (c • w) = 0) : Submodule (Coeff n) (Point (Coeff n)) where
  carrier := g.ker
  zero_mem' := map_zero _
  add_mem' := fun {_ _} hx hy => (g.ker.add_mem hx hy)
  smul_mem' := h

lemma degree_cut {A : Type} [AddCommGroup A] (g : Point (Coeff n) →+ A)
    (h : ∀ (c : Coeff n) w, g w = 0 → g (c • w) = 0) (hs : Surjective g) :
    fieldDegree (cut g h) = Nat.card A :=
  Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective g hs).toEquiv

def minus (h : k ≤ n+1) : Point (Coeff n) →+ Vec (ZMod (101^k)) where
  toFun v := digit h ∘ v.2
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

lemma minus_mul (c : Coeff n) (w : Point (Coeff n)) (hw : minus h w = 0) :
    minus h (c • w) = 0 := by
  funext i
  have he : digit h (w.2 i) = 0 := congrFun hw i
  change digit h (c*w.2 i) = 0
  rw [map_mul,he,mul_zero]

def largeCut := cut (minus h) (minus_mul h)

lemma large_degree : fieldDegree (largeCut h) = 101^(k*4) := by
  have hs : Surjective (minus h) := by
    intro u
    choose y hy using fun i => ZMod.ringHom_surjective (digit h) (u i)
    exact ⟨(0,y),funext hy⟩
  rw [largeCut,degree_cut _ _ hs,Nat.card_fun,Nat.card_zmod,
    show Nat.card Four = 4 by rw [Nat.card_eq_fintype_card]; decide,pow_mul]

lemma large_iff (N : Submodule (Coeff n) (Point (Coeff n))) :
    101^k ≤ Nat.card (kill N id) ↔ N ≤ largeCut h := by
  have e : n+1-k+k = n+1 := by omega
  rw [depth e]
  change (∀ w ∈ N, (101^(n+1-k) : Coeff n) • w.2 = 0) ↔
    ∀ ⦃w⦄, w ∈ N → minus h w = 0
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  rw [funext_iff,funext_iff]
  exact forall_congr' fun i => digit_kill e (w.2 i)

end Gross.Norm
