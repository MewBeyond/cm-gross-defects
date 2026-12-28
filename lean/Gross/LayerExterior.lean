import Gross.LayerLocal

/-! The four exterior equations and a unimodular linear solve.
The four remaining minors are ordered 03,12,13,23. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R : Type} [CommRing R]

def edge (x y : Vec R) (i j : Four) := x i*y j - x j*y i

def rest (x y : Vec R) : Vec R :=
  quad (edge x y i₀ i₃) (edge x y i₁ i₂) (edge x y i₁ i₃) (edge x y i₂ i₃)

def lhs (M : M4 R) : M4 R := Matrix.of fun i =>
  match i with
  | (false,false) => quad (M i₀ i₃) 0 0 0
  | (false,true) => quad 0 (M i₁ i₂) (M i₁ i₃) 0
  | (true,false) => quad 0 (-M i₂ i₁) 0 (M i₂ i₃)
  | (true,true) => quad (M i₃ i₀) 0 (M i₃ i₁) (M i₃ i₂)

def rhs (M : M4 R) (X Y : R) : Vec R :=
  quad (-(M i₀ i₁*X+M i₀ i₂*Y)) (M i₁ i₀*X) (M i₂ i₀*Y) 0

lemma four_eq (f : Four → R) : ∑ i, f i = f i₀ + f i₁ + f i₂ + f i₃ := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,i₀,i₁,i₂,i₃]
  ring

lemma component (M : M4 R) (v : Vec R) (i : Four) :
    (M *ᵥ v) i = M i i₀ * v i₀ + M i i₁ * v i₁ + M i i₂ * v i₂ + M i i₃ * v i₃ :=
  four_eq (fun j => M i j * v j)

def Flat (M : M4 R) (x y : Vec R) : Prop :=
  ∀ i, x i * (M *ᵥ y) i = y i * (M *ᵥ x) i

lemma exterior (M : M4 R) (x y : Vec R) :
    Flat M x y ↔ lhs M *ᵥ rest x y = rhs M (edge x y i₀ i₁) (edge x y i₀ i₂) := by
  have eq (i : Four) :
      x i * (M *ᵥ y) i = y i * (M *ᵥ x) i ↔
      (lhs M *ᵥ rest x y) i = rhs M (edge x y i₀ i₁) (edge x y i₀ i₂) i := by
    rcases i with ⟨j,k⟩
    cases j <;> cases k <;>
      simp only [component,lhs,Matrix.of_apply,rest,rhs,edge,i₀,i₁,i₂,i₃,quad] <;>
      constructor <;> intro h <;> (first | linear_combination h | linear_combination -h)
  rw [funext_iff]
  exact forall_congr' eq

structure Data (M : M4 R) where
  regular : IsUnit M
  two : IsUnit (2:R)
  solve : IsUnit (lhs M)
  A : Vec R
  D : Vec R
  atA : lhs M *ᵥ A = rhs M 1 0
  atD : lhs M *ᵥ D = rhs M 0 1

variable {M : M4 R} (B : Data M)

def Data.tail (X Y : R) : Vec R := X • B.A + Y • B.D

lemma Data.solution (X Y : R) :
    lhs M *ᵥ B.tail X Y = rhs M X Y := by
  rw [Data.tail,mulVec_add,mulVec_smul,mulVec_smul,B.atA,B.atD]
  funext i
  rcases i with ⟨j,k⟩
  cases j <;> cases k <;>
    simp only [rhs,Pi.add_apply,Pi.smul_apply,smul_eq_mul,quad] <;> ring

lemma Data.flat_iff (x y : Vec R) : Flat M x y ↔
    rest x y = B.tail (edge x y i₀ i₁) (edge x y i₀ i₂) := by
  rw [exterior,← B.solution]
  exact (vec_injective B.solve).eq_iff

lemma Data.tail_at (X Y : R) (i : Four) : B.tail X Y i = X * B.A i + Y * B.D i := rfl

end Gross.Layer
