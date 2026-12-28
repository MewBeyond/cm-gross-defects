import Gross.ColumnChart

/-! Coordinates and the inverse map on the overlapping rank chart. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Submodule Finset

variable {S Z J H K : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H] [Field K]

namespace Index
variable (d : Index S J H) (M N : Matrix (S ⊕ Z) S K) (a₀ v : S → K)
    (a : S → J → K) (b : S → H → K)

def encode : d.Data Z → K :=
  Sum.elim a₀ (Sum.elim
    (Sum.elim (fun u => M (.inl (d.g u.2)) (d.f u.1))
      (Sum.elim (fun u => M (.inr u.1) (d.f u.2))
                (fun u => N (.inr u.1) (d.g u.2))))
    (Sum.elim (Sum.elim (fun u => a u.1 u.2) (fun u => b u.1 u.2)) (fun i => v i)))

omit [Fintype Z] in
lemma expand_a (h : Frame M d.f a) (j : S) (i : S ⊕ Z) :
    (∑ k, d.coef (d.encode M N a₀ v a b) j k * M i (d.f k)) = M i j := by
  by_cases hj : j ∈ spare d.f
  · simpa only [coef,dif_pos hj,encode,Sum.elim_inr,Sum.elim_inl] using h.eq j i
  obtain ⟨r,rfl⟩ := is_chosen _ hj
  simp [basis,ite_mul]

omit [Fintype Z] in
lemma expand_b (h : Frame N d.g b) (j : S) (i : S ⊕ Z) :
    (∑ k, d.dual (d.encode M N a₀ v a b) j k * N i (d.g k)) = N i j := by
  by_cases hj : j ∈ spare d.g
  · simpa only [dual,dif_pos hj,encode,Sum.elim_inr,Sum.elim_inl] using h.eq j i
  obtain ⟨r,rfl⟩ := is_chosen _ hj
  simp [dual_basis,ite_mul]

omit [Fintype Z] in
lemma decode (h : ∀ i j, M (.inl i) j = N (.inl j) i)
    (hm : Frame M d.f a) (hn : Frame N d.g b) :
    d.vert (d.encode M N a₀ v a b) = M ∧ d.horiz (d.encode M N a₀ v a b) = N := by
  let x := d.encode M N a₀ v a b
  have hc (i : S ⊕ Z) (j : J) : d.vert x i (d.f j) = M i (d.f j) := by
    cases i with
    | inl i =>
      rw [at_col,h]
      refine (sum_congr rfl fun k _ => ?_).trans (d.expand_b M N a₀ v a b hn i (.inl (d.f j)))
      rw [← h]
      rfl
    | inr i => exact d.get_bottom x i j
  have he : d.vert x = M := by
    ext i j
    rw [← d.vertical x j i]
    simp_rw [hc]
    exact d.expand_a M N a₀ v a b hm j i
  refine ⟨he,?_⟩
  ext i j
  cases i with
  | inl i =>
    change d.vert x (.inl j) i = N (.inl i) j
    rw [he,h]
  | inr i =>
    rw [← d.horizontal _ j (.inr i)]
    simp_rw [get_right]
    exact d.expand_b M N a₀ v a b hn j (.inr i)

omit [Fintype Z] in
lemma marked (h : ∀ i j, M (.inl i) j = N (.inl j) i)
    (hm : Frame M d.f a) (hn : Frame N d.g b) (hv : M.mulVecLin v = 0) (hp : v d.p = 1) :
    d.vector (d.encode M N a₀ v a b) = v := by
  let x := d.encode M N a₀ v a b
  let w := d.vector x
  have hs (i) (hi : i ∈ spare d.f) : w i = v i := by
    by_cases he : i = d.p
    · rw [he,hp]; exact d.vector_one x
    rw [show w i = d.mark x i from d.vector_extra x i hi,mark,dif_pos (mem_erase.mpr ⟨he,hi⟩)]
    rfl
  have hw : M.mulVecLin w = 0 := by
    change M.mulVecLin (d.vector x) = 0
    rw [← (d.decode M N a₀ v a b h hm hn).1]
    exact funext (d.relation x)
  have ht (i) : (∑ j, (w (d.f j) - v (d.f j)) * M i (d.f j)) = 0 := by
    have e : (∑ j, M i j * (w j - v j)) = 0 :=
      congrFun (show M.mulVecLin (w-v) = 0 by rw [map_sub,hw,hv,sub_self]) i
    rw [split_sum d.f d.hf] at e
    have e' : (∑ j : spare d.f, M i j * (w j - v j)) = 0 :=
      sum_eq_zero fun j _ => by rw [hs _ j.2,sub_self,mul_zero]
    rw [e',add_zero] at e
    exact (sum_congr rfl fun _ _ => mul_comm _ _).trans e
  funext i
  by_cases hi : i ∈ spare d.f
  · exact hs i hi
  obtain ⟨j,rfl⟩ := is_chosen _ hi
  exact sub_eq_zero.mp (hm.piv _ ht j)

end Index

end Gross.Spectrum
