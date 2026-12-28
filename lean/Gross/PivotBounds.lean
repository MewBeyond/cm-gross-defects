import Gross.PivotData

/-! Quantitative estimates for the first moving vector and its three
diagonal changes. -/

noncomputable section
namespace Gross.RealNine

open Matrix Finset
set_option autoImplicit false

def within (A : Nine) := ∀ i j, |A i j - (realTable sample) i j| ≤ 1/20000

lemma small (A : Nine) (h : within A) :
    controls (A-realTable sample) (9/20000) ∧
      bounded ((A-realTable sample) *ᵥ vector pivotV) (7/20000) := by
  constructor
  · apply from_rows
    intro i
    have hm := Finset.sum_le_sum (s := univ) fun j _ => h i j
    norm_num [Pos] at hm
    exact hm
  · intro i
    change |∑ j, (A-realTable sample) i j * vector pivotV j| ≤ _
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    have hs : weight pivotV = 7 := by decide +kernel
    have ht : ∑ j, |vector pivotV j| = 7 := by
      simpa [vector] using (weight_cast pivotV).symm.trans
        (congrArg (Int.cast : ℤ → ℝ) hs)
    calc
      _ ≤ ∑ j, (1/20000)*|vector pivotV j| := by
        apply Finset.sum_le_sum
        intro j _
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _)
      _ = _ := by rw [← Finset.mul_sum,ht]; norm_num

lemma checks (i : Pos) :
    (realTable sample *ᵥ vector pivotV) i = vector firstShift i * vector pivotV i ∧
    ∑ j, |(realTable sample) i j| ≤ 8 ∧ |vector firstShift i| ≤ 2 ∧
    (chosen i → 1 ≤ |vector pivotV i|) ∧
    (chosen i = false → vector firstShift i = 0) ∧ |vector pivotW i| ≤ 5 := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅⟩ := v_check i
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simpa [realTable,vector,Matrix.mulVec,dotProduct,h₀] using
      (sum_cast (sample i) (entry pivotV)).symm
  · change ∑ j : Pos, |(entry (sample i) j : ℝ)| ≤ 8
    rw [← weight_cast]
    exact_mod_cast h₁
  · unfold vector
    exact_mod_cast h₂
  · intro hi
    unfold vector
    exact_mod_cast h₃ hi
  · intro hi
    simp [vector,h₄ hi]
  · unfold vector
    exact_mod_cast h₅

lemma stage_eq : realTable stage = realTable sample - diagonal (vector firstShift) := by
  ext i j
  simp [realTable,vector,shift_check,Matrix.diagonal_apply]

def ratios (A : Nine) (x : Column) : Column := fun i =>
  if chosen i then (A *ᵥ x) i / x i else 0

lemma output_bound (A : Nine) (h : within A) (x : Column)
    (hx : ∀ i, |x i - vector pivotV i| < 283/100000) (i : Pos) :
    |(A *ᵥ x) i - vector firstShift i*x i| ≤ 29/1000 := by
  let M := realTable sample
  let v := vector pivotV
  have hv : bounded (x-v) (283/100000) := fun k => (hx k).le
  have ht : controls M 8 := from_rows M 8 fun k => (checks k).2.1
  have h₁ := ht _ _ hv i
  obtain ⟨u,h₂⟩ := small A h
  have h₃ := u _ _ hv i
  have h₄ := h₂ i
  have h₅ : |vector firstShift i * (x-v) i| ≤ 2*(283/100000) := by
    rw [abs_mul]
    exact mul_le_mul (checks i).2.2.1 (hv i) (abs_nonneg _) (by norm_num)
  have e : (A *ᵥ x) i - vector firstShift i*x i =
      (M *ᵥ (x-v)) i + ((A-realTable sample) *ᵥ (x-v)) i +
      ((A-realTable sample) *ᵥ vector pivotV) i - vector firstShift i*(x-v) i := by
    dsimp only [M,v]
    simp only [Matrix.sub_mulVec,Matrix.mulVec_sub,Pi.sub_apply,(checks i).1]
    ring
  rw [e]
  rw [abs_le] at h₁ h₃ h₄ h₅ ⊢
  constructor <;> linarith

lemma nonvanish (x : Column) (hx : ∀ i, |x i - vector pivotV i| < 283/100000)
    (i : Pos) (hi : chosen i) : 997/1000 < |x i| := by
  have h := (checks i).2.2.2.1 hi
  linarith [abs_sub_abs_le_abs_sub (vector pivotV i) (x i),
    abs_sub_comm (vector pivotV i) (x i),hx i]

lemma ratio_bound (A : Nine) (h : within A) (x : Column)
    (hx : ∀ i, |x i - vector pivotV i| < 283/100000) (i : Pos) :
    |ratios A x i - vector firstShift i| ≤ 59/2000 := by
  by_cases hi : chosen i
  · have h₀ := nonvanish x hx i hi
    have hp : 0 < |x i| := by linarith
    have hn := abs_pos.mp hp
    rw [ratios,if_pos hi,div_sub' hn,mul_comm (x i) (vector firstShift i),abs_div,div_le_iff₀ hp]
    linarith [output_bound A h x hx i]
  · rw [ratios,if_neg hi,(checks i).2.2.2.2.1 (Bool.eq_false_iff.mpr hi)]
    norm_num

lemma last_controls (A : Nine) (h : within A) (x : Column)
    (hx : ∀ i, |x i - vector pivotV i| < 283/100000) :
    controls (A - diagonal (ratios A x) - realTable stage) (3/100) := by
  rw [stage_eq,sub_sub_sub_comm,diagonal_sub]
  apply from_rows
  intro i
  have h₁ : (∑ j, |(A - realTable sample) i j|) ≤ (9:ℝ)/20000 := by
    have hm := Finset.sum_le_sum (s := univ) fun j _ => h i j
    norm_num [Pos] at hm
    exact hm
  simp only [Matrix.sub_apply]
  apply le_trans (Finset.sum_le_sum fun j _ => abs_sub _ _)
  rw [Finset.sum_add_distrib]
  have h₂ : (∑ j, |diagonal (fun k => ratios A x k - vector firstShift k) i j|) =
      |ratios A x i - vector firstShift i| := by
    simp [Matrix.diagonal_apply,apply_ite abs]
  rw [h₂]
  simp only [Matrix.sub_apply] at h₁
  linarith [ratio_bound A h x hx i]

end Gross.RealNine
