import Gross.BoxSolves
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Typical corank two on an open set of the 72 free real inputs. -/

noncomputable section
namespace Gross.RealNine

open Matrix
set_option autoImplicit false

abbrev Off := {ij : Pos × Pos // ij.1 ≠ ij.2}

def supplied (A : Nine) (k : Off) := A k.val.1 k.val.2

def center : Off → ℝ := supplied (realTable sample)

def fill (t : Off → ℝ) : Nine :=
  Matrix.of fun i j => if h : i ≠ j then t ⟨(i,j),h⟩ else (realTable sample) i i

def ranks (t : Off → ℝ) : Set ℕ :=
  {r | ∃ A : Nine, supplied A = t ∧ A.rank = r}

lemma box_criterion (hv : validates sample polynomials squares multipliers)
    (t : Off → ℝ) (h : ∀ k, |t k - center k| ≤ 1/20000) : IsLeast (ranks t) 7 := by
  have lower (A : Nine) (hA : supplied A = t) : 7 ≤ A.rank := by
    apply seven hv
    intro i j hij
    specialize h ⟨(i,j),hij⟩
    rw [← hA] at h
    change |A i j - (entry (sample i) j : ℝ)| ≤ _ at h
    rw [abs_sub_comm]
    linarith
  have hbox : within (fill t) := by
    intro i j
    by_cases he : i ≠ j
    · simpa only [fill,Matrix.of_apply,dif_pos he] using h ⟨(i,j),he⟩
    · have eq := not_not.mp he
      subst j
      simp [fill]
  obtain ⟨A,hA,hr⟩ := upper (fill t) hbox
  have ht : supplied A = t := by
    funext k
    rcases k with ⟨⟨i,j⟩,hij⟩
    change A i j = _
    rw [hA i j hij]
    simp [fill,hij]
  refine ⟨⟨A,ht,le_antisymm hr (lower A ht)⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact lower B hB

lemma typical_of_box (h : ∀ t : Off → ℝ,
    (∀ k, |t k - center k| ≤ 1/20000) → IsLeast (ranks t) 7) :
    ∃ U : Set (Off → ℝ), IsOpen U ∧ U.Nonempty ∧ ∀ t ∈ U, IsLeast (ranks t) 7 := by
  let U (k : Off) := {t : Off → ℝ | |t k - center k| < 1/20000}
  have ho (k : Off) : IsOpen (U k) :=
    isOpen_lt ((continuous_apply k).sub continuous_const).abs continuous_const
  refine ⟨⋂ k, U k,isOpen_iInter_of_finite ho,⟨center,?_⟩,fun t ht => h t (fun k => ?_)⟩
  · simp [U]
  exact le_of_lt (show |t k - center k| < 1/20000 from Set.mem_iInter.mp ht k)

end Gross.RealNine
