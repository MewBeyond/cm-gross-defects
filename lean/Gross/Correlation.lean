import Gross.SmallDegree
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The orthogonal complement of the matrix coefficients can be used
in place of the common kernel of all individual valuations. -/

noncomputable section
namespace Gross.Degree

open Matrix Finset
open scoped Classical
set_option autoImplicit false

variable {G I U K : Type} [Group G] [Fintype G] [Fintype I] [DecidableEq I]
  [AddCommGroup U] [Field K] [CharZero K] (A : Action G I)

/-- Use the place labelled by the inverse group element. This transposes
the signed permutation matrix. -/
def mix (c : I × I → ℚ) (g : G) :=
  ∑ i, c i * A.ρ g i.2 i.1

lemma no_relation (c : I × I → ℚ) (h : vanishes A (mix A c)) (q : I × I) :
    c q = 0 := by
  let r := mix A c
  have hs : ∑ g, r g * r g = 0 := by
    calc
      _ = ∑ g, ∑ i, c i * (r g * A.ρ g i.2 i.1) := by
        refine Finset.sum_congr rfl (fun g _ => ?_)
        change r g * (∑ i, c i * A.ρ g i.2 i.1) = _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_eq_zero
        intro i _
        rw [← Finset.mul_sum]
        exact (congrArg (fun t => c i * t) (h i.2 i.1)).trans (mul_zero _)
  have er (g : G) : r g = 0 := by
    have e := (Finset.sum_eq_zero_iff_of_nonneg
      (fun (i : G) _ => mul_self_nonneg (r i))).mp hs g (mem_univ _)
    exact (mul_eq_zero.mp e).elim id id
  obtain ⟨i,j⟩ := q
  obtain ⟨g,d,hd⟩ := A.separate j i
  have he := sub_eq_zero.mpr ((er g).trans (er d).symm)
  dsimp only [r,mix] at he
  rw [← Finset.sum_sub_distrib] at he
  simp only [← mul_sub,hd] at he
  rw [Finset.sum_eq_single (i,j)] at he
  · simp at he
    exact he
  · rintro ⟨a,b⟩ _ hne
    by_cases hb : b = j
    · have ha : a ≠ i := fun e => hne (Prod.ext e hb)
      simp [ha]
    simp [hb]
  · simp

def moment (v : G → U →+ ℚ) (i j : I) : U →+ ℚ where
  toFun x := ∑ g, v g x * A.ρ g i j
  map_zero' := by simp
  map_add' x y := by simp [add_mul,Finset.sum_add_distrib]

theorem independent {p : U} {log : U →+ K} (h : PowerKernel p log)
    (v : G → U →+ ℚ) (hp : vanishes A (fun g => v g p))
    (a : I × I → U) (ha : ∀ g q, v g (a q) = A.ρ g q.2 q.1)
    {J : Type} [Fintype J] (b : J → U)
    (hb : ∀ j, vanishes A (fun g => v g (b j)))
    (hi : LinearIndependent ℚ (log ∘ b)) :
    LinearIndependent ℚ (log ∘ Sum.elim a b) := by
  apply (LinearIndependent.iff_fractionRing ℤ ℚ).mp
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let u := ∑ j, c j • Sum.elim a b j
  have hz : log u = 0 := by
    simpa only [u,map_sum,map_zsmul,Function.comp_apply] using hc
  let y := ∑ q, c (.inl q) • a q
  have hy (i j : I) : moment A v i j y = 0 := by
    obtain ⟨m,n,hm,he⟩ := h u hz
    have e := congrArg (moment A v i j) he
    have ep : moment A v i j p = 0 := hp i j
    have eb (k : J) : moment A v i j (b k) = 0 := hb k i j
    rw [map_zsmul,map_zsmul,ep,smul_zero] at e
    have hu := (smul_eq_zero.mp e).resolve_left hm
    dsimp only [u] at hu
    rw [Fintype.sum_sum_type,map_add] at hu
    have hzero : moment A v i j (∑ k, c (.inr k) • b k) = 0 := by
      simp only [map_sum,map_zsmul,eb,smul_zero,Finset.sum_const_zero]
    simp only [Sum.elim_inl,Sum.elim_inr,hzero,add_zero] at hu
    exact hu
  let f (q : I × I) := (c (.inl q) : ℚ)
  have hv (g : G) : mix A f g = v g y := by
    simp only [mix,f,y,map_sum,map_zsmul,zsmul_eq_mul,ha]
  have hm : vanishes A (mix A f) := by
    intro i j
    simp_rw [hv]
    exact hy i j
  have hl (q : I × I) : c (.inl q) = 0 := by
    exact_mod_cast (show (c (.inl q) : ℚ) = 0 from no_relation A f hm q)
  have ht := (LinearIndependent.iff_fractionRing ℤ ℚ).mpr hi
  rw [Fintype.linearIndependent_iff] at ht
  rw [Fintype.sum_sum_type] at hc
  simp only [hl,zero_smul,Finset.sum_const_zero,zero_add] at hc
  exact Sum.rec hl (ht (fun j => c (.inr j)) hc)

end Gross.Degree
