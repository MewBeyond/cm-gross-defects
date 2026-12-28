import Gross.DiscStack

/-! The six equations restricted to the complementary five-space.
The first six minor coordinates can be solved by a square matrix. -/

noncomputable section
namespace Gross.Disc

open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1400000

abbrev M6 (K : Type) := Matrix (Fin 6) (Fin 6) K
abbrev M64 (K : Type) := Matrix (Fin 6) (Fin 4) K

variable {K T : Type} [CommRing K] [CommRing T]

def skew (u v : Fin 5 → K) (i j : Fin 5) := u i * v j - u j * v i

def lead (u v : Fin 5 → K) : Fin 6 → K :=
  let m := skew u v
  ![m 0 1,m 0 2,m 0 3,m 0 4,m 1 2,m 1 3]

def rest (u v : Fin 5 → K) : Fin 4 → K :=
  let m := skew u v
  ![m 1 4,m 2 3,m 2 4,m 3 4]

def front (R : M14 K) (B : Columns K) : M6 K :=
  Matrix.of fun z => lead (B (silent z)) ((R * B) (silent z))

def back (R : M14 K) (B : Columns K) : M64 K :=
  Matrix.of fun z => rest (B (silent z)) ((R * B) (silent z))

lemma map_lead (φ : K →+* T) (u v : Fin 5 → K) (i : Fin 6) :
    φ (lead u v i) = lead (φ ∘ u) (φ ∘ v) i := by
  fin_cases i <;> simp [lead,skew]

lemma map_rest (φ : K →+* T) (u v : Fin 5 → K) (i : Fin 4) :
    φ (rest u v i) = rest (φ ∘ u) (φ ∘ v) i := by
  fin_cases i <;> simp [rest,skew]

lemma map_front (φ : K →+* T) (R : M14 K) (B : Columns K) :
    (front R B).map φ = front (R.map φ) (B.map φ) := by
  ext i j
  have he : (R * B).map φ = (R.map φ) * (B.map φ) := Matrix.map_mul
  simp only [front,Matrix.map_apply,Matrix.of_apply,map_lead,← he]
  rfl

lemma map_back (φ : K →+* T) (R : M14 K) (B : Columns K) :
    (back R B).map φ = back (R.map φ) (B.map φ) := by
  ext i j
  have he : (R * B).map φ = (R.map φ) * (B.map φ) := Matrix.map_mul
  simp only [back,Matrix.map_apply,Matrix.of_apply,map_rest,← he]
  rfl

lemma exterior (s t u v : Fin 5 → K) :
    (s ⬝ᵥ u) * (t ⬝ᵥ v) - (t ⬝ᵥ u) * (s ⬝ᵥ v) =
    (lead s t ⬝ᵥ lead u v) + (rest s t ⬝ᵥ rest u v) := by
  simp [dotProduct,Fin.sum_univ_succ,lead,rest,skew]
  ring

lemma linear_rows (R : M14 K) (B : Columns K) (u v : Fin 5 → K) :
    (∀ z, (B *ᵥ u) (silent z) * (R *ᵥ (B *ᵥ v)) (silent z) =
      (R *ᵥ (B *ᵥ u)) (silent z) * (B *ᵥ v) (silent z)) ↔
    front R B *ᵥ lead u v + back R B *ᵥ rest u v = 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro z
  rw [← sub_eq_zero,mulVec_mulVec,mulVec_mulVec]
  exact iff_of_eq (congrArg (· = 0) (exterior (B (silent z)) ((R * B) (silent z)) u v))

section Solve

variable {F' : Type} [Field F']

lemma solve_graph (P : M6 F') (Q A : M64 F') (hp : IsUnit P)
    (ha : P * A = -Q) (u v : Five F') :
    P *ᵥ lead u v + Q *ᵥ rest u v = 0 ↔ graph A u v := by
  have hh : Q = -(P * A) := by rw [ha,neg_neg]
  rw [hh,neg_mulVec,← mulVec_mulVec,← sub_eq_add_neg,sub_eq_zero,
    (Matrix.mulVec_injective_iff_isUnit.mpr hp).eq_iff]
  rw [funext_iff]
  apply forall_congr'
  intro s
  change head6 u v s = (A s ⬝ᵥ rest u v) ↔ _
  simp [dotProduct,Fin.sum_univ_succ,rest,skew,minor,entry,add_assoc]

end Solve
end Gross.Disc
