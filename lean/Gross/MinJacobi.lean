import Gross.MinSecond

/-! The third weight in the original coordinates, with no extension of scalars. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

abbrev Double (R : Type) := Vec R × Vec R

/-- Pure tensors in four by two coordinates after killing the plus generator. -/
def purePair (t : R × R) : Vec R →ₗ[R] Double R where
  toFun u := (t.1 • u,t.2 • u)
  map_add' u v := by simp [smul_add]
  map_smul' c u := by
    change (t.1 • c • u,t.2 • c • u) = (c • t.1 • u,c • t.2 • u)
    rw [smul_comm t.1 c,smul_comm t.2 c]

variable (B : Data M)

def cyclic (u v w : Vec R) : Double R :=
  purePair (value B v w) u - purePair (value B u w) v + purePair (value B u v) w

/-- Relations from H times W, the wedge of H, and the Jacobi identity. -/
def relations3 (x y : Vec R) : Submodule R (Double R) :=
  Submodule.span R {r |
    (∃ u ∈ rowSpan x y, ∃ t : R × R, r = purePair t u) ∨
    (∃ u : Vec R, r = purePair (value B x y) u) ∨
    (∃ u v w : Vec R, r = cyclic B u v w)}

abbrev Third (x y : Vec R) := Double R ⧸ relations3 B x y

lemma pair_rows (X Y : R) (u v : Vec R) :
    row X Y (value B u v) = pair B X Y u v :=
  (linear B X Y u v).symm

def Equation (X Y : R) (f : Dual R (Vec R)) : Prop :=
  ∀ u v w, f u * pair B X Y v w - f v * pair B X Y u w + f w * pair B X Y u v = 0

lemma triple_vector {X Y : R} (f : Dual R (Vec R)) (h : Equation B X Y f) :
    triple (fun i => f (Norm.single i)) X Y (B.tail X Y) = 0 := by
  have a := h (Norm.single i₀) (Norm.single i₁) (Norm.single i₂)
  have b := h (Norm.single i₀) (Norm.single i₁) (Norm.single i₃)
  have c := h (Norm.single i₀) (Norm.single i₂) (Norm.single i₃)
  have d := h (Norm.single i₁) (Norm.single i₂) (Norm.single i₃)
  simp only [formula,Norm.dot_single] at a b c d
  simp [Norm.cross,quad,Norm.single,i₀,i₁,i₂,i₃] at a b c d
  funext i
  rcases i with ⟨s,t⟩
  cases s <;> cases t <;>
    simp [triple,quad,i₀,i₁,i₂,i₃] <;> assumption

lemma equation_zero {X Y : R} (f : Dual R (Vec R)) (h : Equation B X Y f)
    (hp : IsUnit (pf X Y (B.tail X Y))) : f = 0 := by
  have hv := kill_triple _ hp (triple_vector B f h)
  have ht (i) : f (Norm.single i) = 0 := congrFun hv i
  apply LinearMap.ext
  intro v
  have e : v i₀ • Norm.single i₀ + (v i₁ • Norm.single i₁ +
      (v i₂ • Norm.single i₂ + (v i₃ • Norm.single i₃ + 0))) = v := by
    simpa [Norm.axis] using congrArg Prod.snd (Norm.expand (0,v))
  calc
    f v = _ := congrArg f e.symm
    _ = 0 := by simp [ht]

end Gross.Minimum
