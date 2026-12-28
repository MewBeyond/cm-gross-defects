import Gross.LayerRoots
import Gross.LayerMaximal

/-! Row primitivity and the three forbidden affine parameters
in each of the two charts. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin
set_option maxRecDepth 20000
set_option maxHeartbeats 2800000

def removed (b : Bool) : Finset F :=
  if b then {0,55,21} else {0,15,95}

def Keep (b : Bool) (t : F) := t ∉ removed b

lemma good_count (b : Bool) : Nat.card {t : F // Keep b t} = 98 := by
  have hc : (removed b).card = 3 := by cases b <;> decide +kernel
  unfold Keep
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl (fun x => x ∈ removed b)]
  rw [Fintype.card_coe,hc,ZMod.card]

lemma finite_check (b : Bool) (t : F) :
    (∀ i, (basic true).graph (label b) t i ≠ 0) ↔ Keep b t := by
  have h : ∀ (c : Bool) (r : F), (∀ i, (basic true).graph (label c) r i ≠ 0) ↔
      r ∉ removed c := by decide +kernel
  exact h b t

variable {R : Type} [CommRing R] {M : M4 R} {B : Data M} {ρ : ResidueMap R F}

lemma Fits.graph (h : Fits ρ true B) (z t : R) (i : Four) :
    ρ.hom (B.graph z t i) = (basic true).graph (ρ.hom z) (ρ.hom t) i := by
  rw [map_graph]
  unfold Data.graph Data.tail
  have hA : (B.map ρ.hom).A = (basic true).A := h.1
  have hD : (B.map ρ.hom).D = (basic true).D := h.2
  rw [hA,hD]

theorem Fits.allowed (h : Fits ρ true B) {b : Bool} {z : R}
    (hz : B.pol z = 0) (hb : ρ.hom z = label b) (t : R) :
    B.Allowed z t ↔ Keep b (ρ.hom t) := by
  rw [← finite_check,Data.Allowed,and_iff_right hz]
  apply forall_congr'
  intro i
  rw [← hb,← h.graph]
  exact ⟨fun hu => (hu.map _).ne_zero,fun he => ρ.lift he⟩

end Gross.Layer
