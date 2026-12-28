import Gross.StableSolve

/-! Small inverse witnesses for the upper rank bound. All multiplications
of certificate entries are first checked over the integers. -/

noncomputable section
namespace Gross.RealNine

open Matrix
set_option autoImplicit false

def realTable (m : Data) : Nine := Matrix.of fun i j => (entry (m i) j : ℝ)

def vector (x : List ℤ) : Column := fun i => (entry x i : ℝ)

def divide (m : Data) (d : ℤ) : Nine :=
  Matrix.of fun i j => (entry (m i) j : ℝ)/d

def dotZ (v : List ℤ) (w : Pos → ℤ) : ℤ :=
  ((List.finRange 9).map fun i => entry v i * w i).sum

def weight (v : List ℤ) : ℤ :=
  ((List.finRange 9).map fun i => |entry v i|).sum

def Pass (m b : Data) (v : List ℤ) (J T : Pos → Bool) (c d : ℤ) :=
  0 < d ∧ ∀ i : Pos,
    ((J i = false) → dotZ (m i) (entry v) = 0 ∧
      ∀ j : Pos, dotZ (m i) (fun k => entry (b k) j) = if i = j then d else 0) ∧
    (T i → ∀ j : Pos, entry (b i) j = 0) ∧ weight (b i) ≤ d*c

lemma sum_cast (v : List ℤ) (w : Pos → ℤ) :
    (dotZ v w : ℝ) = ∑ i, (entry v i : ℝ) * (w i : ℝ) := by
  rw [dotZ,← Fin.sum_univ_def]
  push_cast
  rfl

lemma weight_cast (v : List ℤ) :
    (weight v : ℝ) = ∑ i : Pos, |(entry v i : ℝ)| := by
  rw [weight,← Fin.sum_univ_def]
  push_cast
  rfl

lemma separate (f : Pos → ℝ) (d : ℝ) : ∑ i, f i/d = (∑ i, f i)/d := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

lemma inverse_rows {m b : Data} {v : List ℤ} {J T : Pos → Bool} {c d : ℤ}
    (h : Pass m b v J T c d) :
    InverseRows (realTable m) (divide b d) (vector v)
      (fun i => J i) (fun i => T i) c := by
  obtain ⟨hd,h⟩ := h
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  constructor
  · intro i hi
    have hy := ((h i).1 (Bool.eq_false_iff.mpr hi)).1
    change (∑ j : Pos, (entry (m i) j : ℝ) * (entry v j : ℝ)) = 0
    rw [← sum_cast,hy,Int.cast_zero]
  · intro i hi j
    have hy := ((h i).1 (Bool.eq_false_iff.mpr hi)).2 j
    simp only [Matrix.mul_apply,realTable,divide,Matrix.of_apply,← mul_div_assoc,
      separate,← sum_cast,hy]
    split <;> simp [hd'.ne']
  · intro i hi j
    simp [divide,(h i).2.1 hi j]
  · apply from_rows
    intro i
    simp only [divide,Matrix.of_apply,abs_div,abs_of_pos hd',separate,← weight_cast]
    rw [div_le_iff₀ hd',mul_comm]
    exact_mod_cast (h i).2.2

end Gross.RealNine
