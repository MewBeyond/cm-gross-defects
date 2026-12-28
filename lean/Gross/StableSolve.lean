import Gross.RealRank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Quantitative perturbation of a linear solve with several coordinates
fixed. The inverse of the square system is padded by zero rows and
columns. -/

noncomputable section
namespace Gross.RealNine

open Matrix
set_option autoImplicit false

def bounded (v : Column) (r : ℝ) := ∀ i, |v i| ≤ r

def controls (A : Nine) (d : ℝ) :=
  ∀ v : Column, ∀ b : ℝ, bounded v b → bounded (A *ᵥ v) (d*b)

lemma from_rows (B : Nine) (d : ℝ) (h : ∀ i, ∑ j, |B i j| ≤ d) : controls B d := by
  intro v b hv i
  have hb := (abs_nonneg _).trans (hv i)
  change |∑ j, B i j * v j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (h i) hb)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun j _ =>
    (abs_mul _ _).le.trans (mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _))

lemma max_at (u : Column) : ∃ i, bounded u |u i| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |u j|)
    Finset.univ_nonempty
  exact ⟨i,fun j => hi j (Finset.mem_univ _)⟩

lemma perturb_solve (B D : Nine) (v : Column) (c d e r : ℝ)
    (hb : controls B c) (hd : controls D d)
    (he : bounded (D *ᵥ v) e)
    (hlt : c*d < 1) (hr : c*(e+d*r) < r) :
    ∃ x : Column, x + B *ᵥ (D *ᵥ x) = v ∧ ∀ i, |x i - v i| < r := by
  let L : Nine := 1+B*D
  have actL (x : Column) : L *ᵥ x = x+B *ᵥ (D *ᵥ x) := by
    simp only [L,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.mulVec_mulVec]
  have hinj : Function.Injective L.mulVecLin := by
    apply LinearMap.ker_eq_bot.mp
    apply eq_bot_iff.mpr
    intro u hu
    have ht : L *ᵥ u = 0 := LinearMap.mem_ker.mp hu
    rw [actL] at ht
    obtain ⟨i,hi⟩ := max_at u
    have h := hb _ _ (hd _ _ hi) i
    have heq : B *ᵥ (D *ᵥ u) = -u := eq_neg_of_add_eq_zero_right ht
    rw [heq,Pi.neg_apply,abs_neg,← mul_assoc] at h
    have hzero : |u i| ≤ 0 := by
      by_contra! hh
      exact (mul_lt_of_lt_one_left hh hlt).not_ge h
    rw [Submodule.mem_bot]
    exact funext fun j => abs_nonpos_iff.mp ((hi j).trans hzero)
  have hsur : Function.Surjective L.mulVec := Matrix.mulVec_surjective_iff_isUnit.mpr
    (Matrix.mulVec_injective_iff_isUnit.mp hinj)
  obtain ⟨x,hx⟩ := hsur v
  rw [actL] at hx
  refine ⟨x,hx,?_⟩
  obtain ⟨k,hk⟩ := max_at (x-v)
  have hd' : bounded (D *ᵥ x) (e+d*|(x-v) k|) := by
    intro i
    have heq : D *ᵥ x = D *ᵥ v + D *ᵥ (x-v) := by
      rw [← Matrix.mulVec_add,add_sub_cancel]
    rw [heq,Pi.add_apply]
    exact (abs_add_le _ _).trans (add_le_add (he i) (hd _ _ hk i))
  have hp := hb _ _ hd' k
  have heq : B *ᵥ (D *ᵥ x) = -(x-v) := by
    rw [neg_sub]
    exact eq_sub_of_add_eq' hx
  rw [heq,Pi.neg_apply,abs_neg] at hp
  have hk' : |(x-v) k| < r := by
    by_contra! hn
    linarith [mul_le_mul_of_nonneg_left (sub_nonneg.mpr hn) (sub_pos.mpr hlt).le]
  exact fun i => (hk i).trans_lt hk'

structure InverseRows (A B : Nine) (v : Column) (J T : Pos → Prop) (c : ℝ) : Prop where
  zero : ∀ i, ¬ J i → (A *ᵥ v) i = 0
  inv : ∀ i, ¬ J i → ∀ j, (A * B) i j = if i = j then 1 else 0
  fix : ∀ i, T i → ∀ j, B i j = 0
  size : controls B c

lemma InverseRows.solve {M B : Nine} {v : Column} {J T : Pos → Prop} {c : ℝ}
    (h : InverseRows M B v J T c) (A : Nine) (d e r : ℝ)
    (hd : controls (A-M) d) (he : bounded ((A-M) *ᵥ v) e)
    (hlt : c*d < 1) (hr : c*(e+d*r) < r) :
    ∃ x : Column, (∀ i, ¬ J i → (A *ᵥ x) i = 0) ∧
      (∀ i, T i → x i = v i) ∧ ∀ i, |x i - v i| < r := by
  obtain ⟨x,hx,hb⟩ := perturb_solve B (A-M) v c d e r h.size hd he hlt hr
  refine ⟨x,?_,?_,hb⟩
  · intro i hi
    have heq : ((M * B) *ᵥ ((A-M) *ᵥ x)) i = ((A-M) *ᵥ x) i := by
      simp [Matrix.mulVec,dotProduct,h.inv i hi,ite_mul]
    have ht := h.zero i hi
    rw [← hx,Matrix.mulVec_add,Pi.add_apply,Matrix.mulVec_mulVec,heq,
      Matrix.sub_mulVec,Pi.sub_apply] at ht
    linarith
  · intro i hi
    have heq := congrFun hx i
    simpa only [Pi.add_apply,Matrix.mulVec,dotProduct,h.fix i hi,zero_mul,
      Finset.sum_const_zero,add_zero] using heq

end Gross.RealNine
