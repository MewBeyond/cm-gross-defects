import Gross.LayerCyclic

/-! A maximal quotient forces a primitive graph with all four
coordinates invertible. The graph is obtained from its Pluecker vector. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R : Type} [CommRing R] {M : M4 R} (B : Data M)

def Data.graph (z t : R) : Vec R :=
  let T := B.tail 1 z
  quad 1 t (z*t - T i₁) (T i₀*t - T i₂)

def Data.second (z : R) : Vec R := quad 0 1 z (B.tail 1 z i₀)

def Data.Allowed (z t : R) : Prop := B.pol z = 0 ∧ ∀ i, IsUnit (B.graph z t i)

lemma Data.normalize {x y : Vec R} (h : Flat M x y) (hp : edge x y i₀ i₁ = 1) :
    let z := edge x y i₀ i₂
    rest x y = B.tail 1 z ∧ B.pol z = 0 := by
  have h₀ := (B.flat_iff _ _).mp h
  rw [hp] at h₀
  refine ⟨h₀,?_⟩
  have hw := pf_zero x y
  rw [hp,h₀] at hw
  exact hw

lemma Data.graph_of {x y : Vec R} (h : Flat M x y) (h₀ : x i₀ = 1)
    (hp : edge x y i₀ i₁ = 1) :
    x = B.graph (edge x y i₀ i₂) (x i₁) := by
  have e := B.relation h
  rw [hp] at e
  let z := edge x y i₀ i₂
  let T := B.tail 1 z
  have h₂ : x i₀ * T i₁ - x i₁*z + x i₂*1 = 0 := congrFun e i₀
  have h₃ : x i₀ * T i₂ - x i₁*T i₀ + x i₃*1 = 0 := congrFun e i₁
  rw [h₀] at h₂ h₃
  have e₂ : x i₂ = z*x i₁ - T i₁ := by linear_combination h₂
  have e₃ : x i₃ = T i₀*x i₁ - T i₂ := by linear_combination h₃
  exact funext (all_four h₀ rfl e₂ e₃)

lemma Data.graph_flat (z t : R) (h : B.pol z = 0) :
    Flat M (B.graph z t) (B.second z) := by
  apply (B.flat_iff _ _).mpr
  let T := B.tail 1 z
  have he : T i₃-z*T i₂+T i₀*T i₁ = 0 := by
    simpa only [Data.pol,pf,one_mul,T] using h
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [rest,Data.graph,Data.second,edge,quad,i₀,i₁,i₂,i₃,
      one_mul,mul_zero,sub_zero]
  · ring
  · ring
  · simp only [T,i₀,i₁,i₂,i₃] at he
    linear_combination -he

lemma local_unit {x y : Vec R} (h : Flat M x y) (hu : ∀ i, IsUnit (x i)) :
    ((0,y) : Point R) ∈ localSpace M (0,x) := by
  intro i s
  obtain ⟨c,hc⟩ := select_scalar (b := y i) (hu i)
  have hm : (M *ᵥ y) i = c * (M *ᵥ x) i := by
    apply uncancel (hu i)
    rw [h i,hc]
    ring
  refine ⟨c,?_⟩
  cases s
  · rw [at_neg,at_neg]
    simp [hc,hm]
  · rw [at_pos,at_pos]
    simp [hc,hm]

lemma Data.realized (z t : R) (h : B.Allowed z t) : Maximal M (0,B.graph z t) := by
  refine ⟨(0,B.second z),local_unit (B.graph_flat z t h.1) h.2,?_⟩
  change 1*1-t*0 = (1:R)
  ring

end Gross.Layer
