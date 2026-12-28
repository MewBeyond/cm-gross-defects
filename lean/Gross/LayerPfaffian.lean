import Gross.LayerExterior

/-! Primitivity of the map v ↦ v ∧ P follows from Pfaffian
identities that hold over arbitrary commutative rings. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R : Type} [CommRing R] {M : M4 R}

def pf (X Y : R) (T : Vec R) : R := X*T i₃ - Y*T i₂ + T i₀*T i₁

def triple (x : Vec R) (X Y : R) (T : Vec R) : Vec R :=
  quad (x i₀ * T i₁ - x i₁*Y + x i₂*X)
       (x i₀ * T i₂ - x i₁*T i₀ + x i₃*X)
       (x i₀ * T i₃ - x i₂*T i₀ + x i₃*Y)
       (x i₁ * T i₃ - x i₂*T i₂ + x i₃*T i₁)

def adj (X Y : R) (T t : Vec R) : Vec R :=
  quad (X*t i₂-Y*t i₁+T i₀*t i₀)
       (X*t i₃-T i₁*t i₁+T i₂*t i₀)
       (Y*t i₃-T i₁*t i₂+T i₃*t i₀)
       (T i₀*t i₃-T i₂*t i₂+T i₃*t i₁)

lemma pf_id (x : Vec R) (X Y : R) (T : Vec R) :
    adj X Y T (triple x X Y T) = pf X Y T • x := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [adj,triple,pf,quad,i₀,i₁,i₂,i₃,Pi.smul_apply,smul_eq_mul] <;> ring

lemma alternating (x y : Vec R) :
    triple x (edge x y i₀ i₁) (edge x y i₀ i₂) (rest x y) = 0 := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [triple,rest,edge,quad,i₀,i₁,i₂,i₃,Pi.zero_apply] <;> ring

lemma pf_zero (x y : Vec R) :
    pf (edge x y i₀ i₁) (edge x y i₀ i₂) (rest x y) = 0 := by
  simp only [pf,rest,edge,quad,i₀,i₁,i₂,i₃]
  ring

structure ResidueMap (R k : Type) [CommRing R] [CommRing k] where
  hom : R →+* k
  lift : ∀ {u}, hom u ≠ 0 → IsUnit u

variable {k : Type} [CommRing k] [Nontrivial k] (ρ : ResidueMap R k)

include ρ in
lemma triple_unit {x : Vec R} (hx : ∃ i, IsUnit (x i))
    {X Y : R} {T : Vec R} (hp : IsUnit (pf X Y T)) :
    ∃ i, IsUnit (triple x X Y T i) := by
  obtain ⟨i,hi⟩ := hx
  by_contra! h
  let t := triple x X Y T
  have hm (j) : ρ.hom (t j) = 0 := by
    by_contra hn
    exact h j (ρ.lift hn)
  have he : ρ.hom (adj X Y T t i) = 0 := by
    rcases i with ⟨a,b⟩
    cases a <;> cases b <;>
      simp [adj,quad,hm]
  have hn := ((hp.mul hi).map ρ.hom).ne_zero
  unfold t at he
  rw [pf_id,Pi.smul_apply,smul_eq_mul] at he
  exact hn he

variable (B : Data M)

def Data.pol (z : R) : R := pf 1 z (B.tail 1 z)

lemma Data.relation {x y : Vec R} (h : Flat M x y) :
    triple x (edge x y i₀ i₁) (edge x y i₀ i₂)
      (B.tail (edge x y i₀ i₁) (edge x y i₀ i₂)) = 0 := by
  rw [← (B.flat_iff x y).mp h,alternating]

lemma Data.combine (x : Vec R) (X Y : R) :
    triple x X Y (B.tail X Y) =
      X • triple x 1 0 B.A + Y • triple x 0 1 B.D := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [triple,quad,i₀,i₁,i₂,i₃,Data.tail_at,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;> ring

include ρ in
lemma Data.ratio (hd : IsUnit (pf 0 1 B.D)) {x y : Vec R}
    (hx : ∃ i, IsUnit (x i)) (h : Flat M x y) :
    ∃ c : R, edge x y i₀ i₂ = c * edge x y i₀ i₁ := by
  obtain ⟨i,hi⟩ := triple_unit ρ hx hd
  obtain ⟨u,hu⟩ := hi
  have e := congrFun (B.relation h) i
  rw [B.combine,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,Pi.zero_apply,
    ← hu] at e
  refine ⟨-(↑u⁻¹:R) * triple x 1 0 B.A i,?_⟩
  apply uncancel u.isUnit
  rw [← mul_assoc (u:R),← mul_assoc (u:R),
    mul_neg,Units.mul_inv,neg_mul,one_mul]
  linear_combination e

lemma Data.scaled {x y : Vec R} (h : Flat M x y) (c : R)
    (hc : edge x y i₀ i₂ = c * edge x y i₀ i₁) :
    edge x y i₀ i₁ • triple x 1 c (B.tail 1 c) = 0 := by
  have he := B.relation h
  rw [B.combine,hc,mul_comm c,MulAction.mul_smul,← smul_add] at he
  rw [B.combine,one_smul]
  exact he

end Gross.Layer
