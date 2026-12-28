import Gross.Pencil

/-! One linear equation fixes a line through any given local vector. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K : Type*} [Field K]

lemma cross {x y : K × K} (h : Along K x y) : x.1*y.2 = x.2*y.1 := by
  obtain ⟨a,rfl⟩ := h
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

lemma of_cross {x y : K × K} (hx : x ≠ 0) (h : x.1*y.2 = x.2*y.1) :
    Along K x y := by
  by_cases e : x.1 = 0
  · have e' : x.2 ≠ 0 := fun t => hx (Prod.ext e t)
    have hy : y.1 = 0 := (mul_eq_zero.mp (h.symm.trans (by rw [e,zero_mul]))).resolve_left e'
    exact ⟨y.2 / x.2, Prod.ext (by simp [e,hy]) (div_mul_cancel₀ _ e').symm⟩
  · refine ⟨y.1 / x.1, Prod.ext (div_mul_cancel₀ _ e).symm ?_⟩
    change y.2 = y.1 / x.1 * x.2
    rw [div_mul_eq_mul_div, eq_div_iff e, mul_comm, h, mul_comm]

def anchor (x : K × K) := if x = 0 then ((1:K), (0:K)) else x

lemma anchor_ne (x : K × K) : anchor x ≠ 0 := by
  unfold anchor
  split <;> simp_all

lemma anchor_along (x : K × K) : Along K (anchor x) x := by
  by_cases e : x = 0
  · exact ⟨0, by rw [zero_smul,e]⟩
  · rw [anchor,if_neg e]
    exact .refl _

def cut (x : K × K) : K × K →ₗ[K] K :=
  (anchor x).1 • LinearMap.snd K K K - (anchor x).2 • LinearMap.fst K K K

lemma cut_eq {x y : K × K} : cut x y = 0 ↔ Along K (anchor x) y := by
  change (anchor x).1 * y.2 - (anchor x).2 * y.1 = 0 ↔ _
  rw [sub_eq_zero]
  exact ⟨of_cross (anchor_ne x),cross⟩

end Gross
