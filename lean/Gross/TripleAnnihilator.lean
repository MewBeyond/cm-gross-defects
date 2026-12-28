import Gross.TripleLifts

/-! Annihilation of a single wedge and primitivity over a chain ring. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}


variable (B : Data M)

lemma chain_member {n : ℕ} {D : M4 (Coeff n)} (U : Data D) (x y : Vec (Coeff n)) :
    ∃ X Y, pair U X Y x y = 0 ∧ (IsUnit X ∨ IsUnit Y) := by
  rcases Norm.chain n (pair U 1 0 x y) (pair U 0 1 x y) with ⟨c,h⟩|⟨c,h⟩
  · exact ⟨-c,1,by rw [linear,h]; ring,Or.inr isUnit_one⟩
  · exact ⟨1,-c,by rw [linear,h]; ring,Or.inl isUnit_one⟩

lemma pf_bezout (a b : R) (hp : IsUnit (pf (-b) a (B.tail (-b) a))) :
    ∃ u v : R, u*a+v*b = 1 := by
  let T := B.tail (-b) a
  obtain ⟨c,hc⟩ := Layer.select_scalar (b := 1) hp
  refine ⟨c*(-T i₂+B.D i₀*T i₁),c*(-T i₃-B.A i₀*T i₁),?_⟩
  change 1 = c*((-b)*T i₃ - a*T i₂ + T i₀*T i₁) at hc
  have ht : T i₀ = -b*B.A i₀ + a*B.D i₀ := B.tail_at _ _ _
  linear_combination -hc - c*T i₁*ht

lemma scalar_iff {a b u v : R} (he : u*a+v*b = 1) (X Y : R) :
    X*a + Y*b = 0 ↔ ∃ c, X = c*(-b) ∧ Y = c*a := by
  constructor
  · intro h
    refine ⟨u*Y-v*X,?_,?_⟩
    · linear_combination u*h-X*he
    · linear_combination v*h-Y*he
  · rintro ⟨c,rfl,rfl⟩
    ring

theorem single_generator (x y : Vec R) (h : test B x y) (P : Norm.Coords R) :
    Norm.test M P ∧ Norm.applyForm P (0,x) (0,y) = 0 ↔
    ∃ c : R, P = c • Norm.pencil B (-(pair B 0 1 x y)) (pair B 1 0 x y) := by
  obtain ⟨u,v,he⟩ := pf_bezout B _ _ h
  rcases P with ⟨l,X,Y,T⟩
  rw [Norm.local_iff B]
  constructor
  · rintro ⟨⟨rfl,rfl⟩,hxy⟩
    change pair B X Y x y = 0 at hxy
    rw [linear,scalar_iff he] at hxy
    obtain ⟨c,rfl,rfl⟩ := hxy
    refine ⟨c,?_⟩
    exact map_smul (Norm.coordinate B) c (-pair B 0 1 x y,pair B 1 0 x y)
  · rintro ⟨c,hh⟩
    have hh' : (l,X,Y,T) = Norm.coordinate B (c • (-pair B 0 1 x y,pair B 1 0 x y)) := by
      rw [map_smul]
      exact hh
    simp only [Norm.coordinate,LinearMap.coe_mk,AddHom.coe_mk,Norm.pencil,Prod.smul_mk,
      smul_eq_mul,Prod.mk.injEq] at hh'
    obtain ⟨rfl,rfl,rfl,rfl⟩ := hh'
    refine ⟨⟨rfl,rfl⟩,?_⟩
    change pair B (c*(-pair B 0 1 x y)) (c*pair B 1 0 x y) x y = 0
    rw [linear]
    ring

lemma kill_triple (x : Vec R) {X Y : R} {T : Vec R} (h : IsUnit (pf X Y T))
    (e : triple x X Y T = 0) : x = 0 := by
  have he := pf_id x X Y T
  have z : Layer.adj X Y T 0 = 0 := by
    funext i
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;> simp [Layer.adj,quad]
  rw [e,z] at he
  exact funext fun i => unit_zero h (congrFun he.symm i)

end Gross.Triple
