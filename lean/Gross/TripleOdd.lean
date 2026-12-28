import Gross.TripleSingular

/-! Equivariant correction. The middle coordinate is even and the last is odd. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}


def sign (s : Bool) (a : R) := if s then a else -a

def off (c : Vec R) : Norm.Coords R := (c,0,0,0)

lemma off_formula (c : Vec R) (x y : Point R) :
    bilinear (off c) x y = x.1 * Norm.dot c y.2 - y.1 * Norm.dot c x.2 := by
  change Norm.applyForm _ _ _ = _
  have he : Norm.cross (0:R) 0 0 y.2 = 0 := by
    funext i
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;> simp [Norm.cross,quad]
  simp only [Norm.applyForm,off,he,Norm.dot_comm x.2,Norm.dot_zero,add_zero]

variable (B : Data M)

include B in
lemma solve_odd (r : Vec R) :
    ∃ c : Vec R, ∀ i s, bilinear (off c) (Norm.inertia i s) (Norm.other M i s) =
      sign s (r i) := by
  obtain ⟨c,hc⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr B.regular r
  refine ⟨c,fun i s => ?_⟩
  have he : Norm.dot c (M i) = r i := by
    rw [Norm.dot_comm,← show (M *ᵥ c) i = r i from congrFun hc i,component]
    rfl
  cases s <;> simp [off_formula,Norm.inertia,Norm.other,Norm.dot_neg,he,sign]

variable {V : Type} [AddCommGroup V] [Module R V]

def lifts (L : BCH.Law R (Point R) V) (x y : Point R) (b d : V) :=
  ∀ u v, (BCH.E.mk x b u : BCH.E L) * ⟨y,d,v⟩ = ⟨y,d,v⟩ * BCH.E.mk x b u

variable (β : Point R →ₗ[R] Point R →ₗ[R] V) (φ : Point R →ₗ[R] V →ₗ[R] R)

def valid : Prop := (∀ x, β x x = 0) ∧
  ∀ x y z, φ x (β y z) - φ y (β x z) + φ z (β x y) = 0

def law (h : valid β φ) (u d : R) (hu : 2*u = 1) (hd : 3*d = u^2)
    (c : Vec R) : BCH.Law R (Point R) V where
  c := u
  d := d
  half := hu
  twelfth := hd
  β := β
  τ := bilinear (off c)
  φ := φ
  alt := h.1
  alt' := Norm.form_alt (off c)
  jacobi := h.2

include B in
theorem odd_correction (h : valid β φ) (u d : R) (hu : 2*u = 1) (hd : 3*d = u^2)
    (bp bq : Four → V) (hp : φ (1,0) = 0)
    (hb : ∀ i s, β (Norm.inertia i s) (Norm.other M i s) = 0) :
    ∃ c, ∀ i s, lifts (law β φ h u d hu hd c)
      (Norm.inertia i s) (Norm.other M i s) (bp i) (bq i) := by
  let r := fun i => φ (0,M i) (bp i) - φ (0,Norm.single i) (bq i)
  obtain ⟨c,hc⟩ := solve_odd B r
  refine ⟨c,fun i s a b => ?_⟩
  rw [BCH.commutes]
  refine ⟨hb i s,?_⟩
  change bilinear (off c) (Norm.inertia i s) (Norm.other M i s) +
    φ (Norm.inertia i s) (bq i) - φ (Norm.other M i s) (bp i) = 0
  rw [hc]
  have ha (v : Vec R) : φ (1,v) = φ (0,v) := by
    rw [show ((1,v) : Point R) = (1,0)+(0,v) by simp,map_add,hp,zero_add]
  have hn (v : Vec R) : φ (0,-v) = -φ (0,v) := by
    rw [show ((0,-v) : Point R) = -(0,v) by simp,map_neg]
  cases s <;> simp only [sign,r,Norm.inertia,Norm.other,Bool.false_eq_true,if_false,
    if_true,ha,hn,LinearMap.neg_apply] <;> ring

theorem additive (h : valid β φ) (u d : R) (hu : 2*u = 1) (hd : 3*d = u^2)
    (c x y : Vec R) (hx : φ (0,x) = 0) (hy : φ (0,y) = 0)
    (hb : β (0,x) (0,y) = 0) (a b : V) (z w : R) :
    (BCH.E.mk (0,x) a z : BCH.E (law β φ h u d hu hd c)) * ⟨(0,y),b,w⟩ =
      ⟨(0,x+y),a+b,z+w⟩ := by
  change BCH.compose _ _ _ = _
  apply BCH.E.ext <;> simp [BCH.compose,BCH.last,law,hb,hx,hy,off_formula]

end Gross.Triple
