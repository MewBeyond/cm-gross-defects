import Gross.TripleCommute

/-! A singular member supplies the extra character in the Jacobi identity. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}


def asLinear (P : Norm.Coords R) (x : Point R) : Point R →ₗ[R] R where
  toFun := Norm.applyForm P x
  map_add' y z := by simpa only [one_smul,one_mul] using Norm.form_right P x y z 1
  map_smul' c y := by
    have hz : Norm.applyForm P x 0 = 0 := Norm.at_zero (Norm.table_laws P) x
    simpa only [hz,add_zero,smul_eq_mul,RingHom.id_apply] using Norm.form_right P x y 0 c

def bilinear (P : Norm.Coords R) : Point R →ₗ[R] Point R →ₗ[R] R where
  toFun := asLinear P
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change Norm.applyForm P (x+y) z = Norm.applyForm P x z + Norm.applyForm P y z
    rw [Norm.form_skew,Norm.form_skew P x,Norm.form_skew P y,← neg_add]
    exact congrArg Neg.neg (map_add (asLinear P z) x y)
  map_smul' c x := by
    apply LinearMap.ext
    intro y
    change Norm.applyForm P (c • x) y = c * Norm.applyForm P x y
    rw [Norm.form_skew,Norm.form_skew P x y,mul_neg]
    exact congrArg Neg.neg (map_smul (asLinear P y) c x)

lemma on_minus (B : Data M) (X Y : R) (x y : Point R) :
    bilinear (Norm.pencil B X Y) x y = pair B X Y x.2 y.2 := by
  change Norm.applyForm _ _ _ = _
  simp [pair,Norm.applyForm,Norm.pencil,Norm.dot_zero]

lemma proj_on (B : Data M) (z : R) (v : R × R) :
    Norm.project B z (quad v.1 v.2 0 0) = v := by
  simp [Norm.project,Norm.col,Data.graph,Data.second,Norm.dot,quad,i₀,i₁,i₂,i₃]

lemma normal (x y : F × F) (h : area x y = 0) :
    ∃ u : F × F, u ≠ 0 ∧ area u x = 0 ∧ area u y = 0 := by
  by_cases hx : x = 0
  · subst x
    by_cases hy : y = 0
    · subst y
      exact ⟨(1,0),by simp,by simp [area],by simp [area]⟩
    exact ⟨y,hy,by simp [area],by unfold area;ring⟩
  exact ⟨x,hx,by unfold area;ring,h⟩

def relation (β : Point R →ₗ[R] Point R →ₗ[R] R) (η : Point R →ₗ[R] R) : Prop :=
  ∀ a b c, η a * β b c - η b * β a c + η c * β a b = 0

lemma pluecker (u x y z : R × R) :
    area u x * area y z - area u y * area x z + area u z * area x y = 0 := by
  unfold area
  ring

variable {D : M4 F} (B : Data D)

theorem singular {z : F} (hz : B.pol z = 0) (x y : Vec F)
    (h : pair B 1 z x y = 0) :
    ∃ η : Point F →ₗ[F] F, Surjective η ∧ η (0,x) = 0 ∧ η (0,y) = 0 ∧
      relation (bilinear (Norm.pencil B 1 z)) η := by
  rw [project_area B hz] at h
  obtain ⟨u,hu,hx,hy⟩ := normal _ _ h
  let w : Point F := (0,quad u.1 u.2 0 0)
  let β := bilinear (Norm.pencil B 1 z)
  have he (a b) : β a b = area (Norm.project B z a.2) (Norm.project B z b.2) := by
    unfold β
    rw [on_minus,project_area B hz]
  have e (a) : β w a = area u (Norm.project B z a.2) := by
    rw [he,show Norm.project B z w.2 = u from proj_on _ _ _]
  refine ⟨β w,?_,(e _).trans hx,(e _).trans hy,?_⟩
  · intro c
    obtain ⟨t,ht⟩ := zip_onto u hu c
    refine ⟨(0,quad t.1 t.2 0 0),?_⟩
    rw [e]
    exact (congrArg (area u) (proj_on B z t)).trans ht
  · change relation β (β w)
    intro a b c
    rw [e,e,e,he,he,he]
    exact pluecker _ _ _ _

end Gross.Triple
