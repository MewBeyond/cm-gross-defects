import Gross.CrossBlock
import Gross.Budget

/-! The two rectangular nullities differ by at most the number of
extra rows. A bound on the joint degree fixes both at once. -/

noncomputable section
namespace Gross.Bilateral

open Module Submodule CrossBlock Matrix
open scoped Classical
set_option autoImplicit false

variable {K F S Z : Type} [Field K] [Field F] [Algebra F K] [Fintype S] [Fintype Z]

def pad : (S → K) →ₗ[K] (S ⊕ Z → K) where
  toFun x := Sum.elim x 0
  map_add' x y := by ext i; cases i <;> simp
  map_smul' a x := by ext i; cases i <;> simp

omit [Fintype S] [Fintype Z] in
lemma inject_pad : Function.Injective (pad (K := K) (S := S) (Z := Z)) :=
  fun _ _ h => funext fun i => congrFun h (.inl i)

variable (B C : Matrix (S ⊕ Z) S K) (d : S → K)

theorem gap (hc : ∀ i j, B (.inl i) j = C (.inl j) i) :
    finrank K (solution B d) ≤ finrank K (solution C d) + Fintype.card Z := by
  have hi : (solution B d).map pad ≤ LinearMap.ker (shift C d).transpose.mulVecLin := by
    rintro _ ⟨x,hx,rfl⟩
    change x ∈ solution B d at hx
    rw [solution,← shift_eq,LinearMap.mem_ker] at hx
    rw [LinearMap.mem_ker]
    funext i
    have h : (∑ j, shift B d (.inl i) j * x j) = 0 := congrFun hx (.inl i)
    change (∑ j, shift C d j i * (pad x) j) = 0
    rw [Fintype.sum_sum_type]
    simp only [pad,LinearMap.coe_mk,AddHom.coe_mk,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,
      mul_zero,Finset.sum_const_zero,add_zero,← overlap B C d hc,h]
  have he := finrank_mono hi
  rw [← (Submodule.equivMapOfInjective (pad (Z := Z)) inject_pad (solution B d)).finrank_eq] at he
  have ht := (shift C d).transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank,Matrix.rank_transpose,finrank_pi,Fintype.card_sum] at ht
  have hh := shift_size C d
  omega

lemma price_identity {k t z : ℕ} (h : k ≤ t+z) :
    price k t z + t*k = k*(k+z)+t*(t+z) := by
  rw [price,add_assoc,← Nat.mul_add,Nat.sub_add_cancel h]

lemma price_ge {k t z : ℕ} (hk : 0 < k) : k ≤ price k t z :=
  (Nat.le_mul_of_pos_right k (by omega : 0 < k+z)).trans (Nat.le_add_right _ _)

set_option maxHeartbeats 1300000 in
lemma strict_budget {k t i j z : ℕ} (hk : 0 < k) (ha : k ≤ t+z) (hb : t ≤ k+z)
    (hi : k ≤ i) (hj : t ≤ j) (hg : i ≤ j+z)
    (he : price i j z - i ≤ price k t z - k) : i = k ∧ j = t := by
  have h1 := price_identity ha
  have h2 := price_identity hg
  have h3 := price_ge (t := t) (z := z) hk
  have h4 := price_ge (t := j) (z := z) (hk.trans_le hi)
  have he' : price i j z + k ≤ price k t z + i := by omega
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le hj
  have hu := Nat.mul_le_mul_left u (show t+1 ≤ 2*k+z by omega)
  have hv := Nat.mul_le_mul_left v (show k ≤ 2*t+z by omega)
  have e : u*u + v*v ≤ u*v := by nlinarith only [he',h1,h2,hu,hv]
  have : u*v ≤ u*u ∨ u*v ≤ v*v := by
    rcases le_total u v with h|h
    · exact Or.inr (Nat.mul_le_mul_right _ h)
    · exact Or.inl (Nat.mul_le_mul_left _ h)
  rcases this with H|H
  · have hz : v = 0 := Nat.eq_zero_of_le_zero (by nlinarith only [e,H])
    subst v
    simp at e
    simp [e]
  · have hz : u = 0 := Nat.eq_zero_of_le_zero (by nlinarith only [e,H])
    subst u
    simp at e
    simp [e]

theorem exact_cost (h : AlgebraicIndependent F (entries B C))
    (hc : ∀ i j, B (.inl i) j = C (.inl j) i) (v : S → K)
    (hv : v ∈ solution B d) (hn : ∀ j, v j ≠ 0)
    {k t a b : ℕ} (hk : 0 < k) (ha : k ≤ t + Fintype.card Z)
    (hb : t ≤ k + Fintype.card Z) (hl : k ≤ finrank K (solution B d))
    (hr : t ≤ finrank K (solution C d)) (hd : Fits F d a) (hw : Fits F v b)
    (ht : a+b = Fintype.card S + (price k t (Fintype.card Z) - k)) :
    finrank K (solution B d) = k ∧ finrank K (solution C d) = t ∧
    ExactCost F d a ∧ ExactCost F v b ∧ ExactCost F (Sum.elim d v) (a+b) := by
  have hg := gap B C d hc
  have hj := (prices B C d h hc v hv hn (by omega) hg).2
  have hp := (hd.join hw).bound hj
  rw [ht] at hp
  obtain ⟨h1,h2⟩ := strict_budget hk ha hb hl hr hg (Nat.le_of_add_le_add_left hp)
  refine ⟨h1,h2,exact_of_join ?_ hd hw⟩
  rw [ht,← h1,← h2]
  exact hj

end Gross.Bilateral
