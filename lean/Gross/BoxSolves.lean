import Gross.PivotBounds

/-! Two solves yield an actual rank-seven completion in the certified box. -/

noncomputable section
namespace Gross.RealNine

open Matrix Module Submodule
set_option autoImplicit false

def agrees (A B : Nine) := ∀ i j, i ≠ j → B i j = A i j

lemma rank_upper (A : Nine) (u v : Column) (hu : A *ᵥ u = 0)
    (hv : A *ᵥ v = 0) (h₀ : u 0 = 1) (h₁ : v 0 = 0) (h₂ : v 4 = 1) :
    A.rank ≤ 7 := by
  have hn : u ≠ 0 := fun e => by simp [e] at h₀
  let K := LinearMap.ker A.mulVecLin
  have hk : (Submodule.span ℝ ({u} : Set Column)) ≤ K :=
    (span_singleton_le_iff_mem u K).mpr (LinearMap.mem_ker.mpr hu)
  have hl : (Submodule.span ℝ ({u} : Set Column)) < K := by
    apply lt_of_le_not_ge hk
    intro h
    obtain ⟨a,ha⟩ := mem_span_singleton.mp (h (show v ∈ K from LinearMap.mem_ker.mpr hv))
    have ha' : a = 0 := by simpa [h₀,h₁] using congrFun ha 0
    simpa [ha',h₂] using congrFun ha 4
  have hlt := Submodule.finrank_lt_finrank_of_lt hl
  rw [finrank_span_singleton hn] at hlt
  have e : A.rank + finrank ℝ K = 9 := by
    simpa [Pos,K,Matrix.rank] using A.mulVecLin.finrank_range_add_finrank_ker
  have hlo : 1 < finrank ℝ K := hlt
  clear hlt
  omega

lemma sub_diag (A : Nine) (q x : Column) (i : Pos) :
    ((A-diagonal q) *ᵥ x) i = (A *ᵥ x) i - q i*x i := by
  rw [Matrix.sub_mulVec,Pi.sub_apply,Matrix.mulVec_diagonal]

theorem upper (A : Nine) (h : within A) : ∃ B, agrees A B ∧ B.rank ≤ 7 := by
  obtain ⟨x,hx,hc,hb⟩ := first.solve A (9/20000) (7/20000) (283/100000)
    (small A h).1 (small A h).2 (by norm_num) (by norm_num)
  have hx₀ : x 0 = 1 := (hc 0 (by decide)).trans (by
    rw [vector,show entry pivotV (0:Pos) = 1 from by decide,Int.cast_one])
  have hxz (i : Pos) (hi : lastTwo i) : x i = 0 := by
    have ht : ∀ j, lastTwo j = true → entry pivotV j = 0 := by decide
    rw [hc i (by simp [controlV,hi]),vector,ht i hi,Int.cast_zero]
  let N := A-diagonal (ratios A x)
  have hn (i : Pos) : (N *ᵥ x) i = 0 := by
    dsimp only [N]
    rw [sub_diag,ratios]
    by_cases hi : chosen i
    · have hne : x i ≠ 0 := abs_pos.mp (lt_trans (by norm_num) (nonvanish x hb i hi))
      rw [if_pos hi,div_mul_cancel₀ _ hne,sub_self]
    · rw [if_neg hi,hx i hi,zero_mul,sub_zero]
  have ht := last_controls A h x hb
  have hw : bounded (vector pivotW) 5 := fun i => (checks i).2.2.2.2.2
  obtain ⟨y,hy,hyc,hyb⟩ := second.solve N (3/100) ((3/100)*5) 2 ht
    (ht _ _ hw) (by norm_num) (by norm_num)
  have hy₀ : y 0 = 0 := (hyc 0 (by decide)).trans (by
    rw [vector,show entry pivotW (0:Pos) = 0 from by decide,Int.cast_zero])
  have hy₄ : y 4 = 1 := (hyc 4 (by decide)).trans (by
    rw [vector,show entry pivotW (4:Pos) = 1 from by decide,Int.cast_one])
  have hy₅ : y 5 ≠ 0 := by
    intro he
    have hc' := hyb 5
    rw [he,vector,show entry pivotW (5:Pos) = 2 from by decide] at hc'
    norm_num at hc'
  let q : Column := fun i => if lastTwo i then (N *ᵥ y) i / y i else 0
  refine ⟨N-diagonal q,?_,rank_upper _ x y ?_ ?_ hx₀ hy₀ hy₄⟩
  · intro i j hij
    simp [N,hij]
  · funext i
    rw [sub_diag,hn]
    by_cases hi : lastTwo i
    · simp [hxz i hi]
    · simp [q,hi]
  · funext i
    rw [sub_diag]
    by_cases hi : lastTwo i
    · have hne : y i ≠ 0 := by
        have hor : ∀ j, lastTwo j = true → j = 4 ∨ j = 5 := by decide
        rcases hor i hi with rfl|rfl
        · simp [hy₄]
        exact hy₅
      simp [q,hi,div_mul_cancel₀ _ hne]
    · simp [q,hi,hy i hi]

end Gross.RealNine
