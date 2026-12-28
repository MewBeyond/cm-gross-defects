import Gross.Local

/-! A single character can simultaneously see every nonzero local image. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]
  {L : ι → V →ₗ[K] W} {U : Submodule K V}

lemma findOutside [FiniteDimensional K V] {S T : Submodule K V}
    (h : finrank K S < finrank K T) : ∃ x ∈ T, x ∉ S := by
  by_contra! hn
  exact h.not_ge (Submodule.finrank_mono (show T ≤ S from fun x hx => hn x hx))

lemma detect [Infinite K] (S : Finset ι) (L : ι → V →ₗ[K] W) (U : Submodule K V)
    (pos : ∃ x ∈ U, x ≠ 0) :
    ∃ x ∈ U, x ≠ 0 ∧ ∀ i ∈ S, L i x = 0 → ∀ y ∈ U, L i y = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    obtain ⟨x,hx,hne⟩ := pos
    exact ⟨x, hx, hne, by simp⟩
  | @insert j S _ ih =>
    obtain ⟨x,hx,hne,hd⟩ := ih
    by_cases h : ∀ y ∈ U, L j y = 0
    · exact ⟨x,hx,hne,by
        intro i hi
        rcases Finset.mem_insert.mp hi with rfl|hi
        · exact fun _ => h
        · exact hd i hi⟩
    push_neg at h
    obtain ⟨y,hy,hj⟩ := h
    let bad (i : S) := {a : K | L i x ≠ 0 ∧ L i x + a • L i y = 0}
    have hb : ∀ i : S, (bad i).Finite := by
      intro i
      by_cases hi : L i x = 0
      · simp [bad,hi]
      · exact (avoid_zero (K := K) (y := L i y) (Or.inl hi)).subset fun _ ha => ha.2
    obtain ⟨a,ha⟩ := ((Set.finite_iUnion hb).union
      (avoid_zero (K := K) (x := L j x) (Or.inr hj))).exists_notMem
    have t : L j (x + a • y) ≠ 0 := by
      rw [map_add,map_smul]
      exact fun e => ha (Or.inr e)
    refine ⟨x + a • y, U.add_mem hx (U.smul_mem _ hy), fun e => t (by rw [e,map_zero]), ?_⟩
    intro i hi he
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (t he).elim
    · apply hd i hi
      by_contra H
      rw [map_add,map_smul] at he
      exact ha (Or.inl (Set.mem_iUnion.mpr ⟨⟨i,hi⟩,H,he⟩))

theorem Thin.realize [Finite ι] [Infinite K] [FiniteDimensional K V] (h : Thin L U)
    (pos : 0 < finrank K U) : ∃ x ∈ U, x ≠ 0 ∧ U ≤ fiber L x := by
  letI := Fintype.ofFinite ι
  have hp : ∃ x ∈ U, x ≠ 0 := by
    simpa using findOutside (S := (⊥ : Submodule K V)) (T := U) (by simpa using pos)
  obtain ⟨x,hx,hne,hd⟩ := detect Finset.univ L U hp
  refine ⟨x,hx,hne,?_⟩
  intro y hy i
  by_cases hi : L i x = 0
  · exact ⟨0, by rw [hd i (Finset.mem_univ i) hi y hy,zero_smul]⟩
  obtain ⟨_,hw⟩ := h i
  exact ((hw x hx).swap hi).trans (hw y hy)

/-- An affine family of distinct projective characters. The excluded parameters
are the possible cancellations of a local restriction. -/
def Pencil (L : ι → V →ₗ[K] W) (k : ℕ) : Prop :=
  ∃ x y : V, x ≠ 0 ∧ ¬ Along K x y ∧
    (∀ a b : K, Along K (x + a • y) (x + b • y) → a = b) ∧
    {a : K | finrank K (fiber L (x + a • y)) < k}.Finite

lemma distinct_line {x y : V} (hx : x ≠ 0) (hy : ¬ Along K x y)
    (a b : K) (h : Along K (x + a • y) (x + b • y)) : a = b := by
  obtain ⟨c,hc⟩ := h
  rw [smul_add,smul_smul] at hc
  have eq : (b-c*a) • y = (c-1) • x := by
    rw [sub_smul, sub_smul, one_smul]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (b • y)]; exact hc)
  have hbc : b-c*a = 0 := by
    by_contra hne
    apply hy
    exact ⟨(b-c*a)⁻¹*(c-1),by rw [mul_smul,← eq,inv_smul_smul₀ hne]⟩
  rw [hbc, zero_smul] at eq
  have h1 := sub_eq_zero.mp ((smul_eq_zero.mp eq.symm).resolve_right hx)
  rw [h1,one_mul] at hbc
  exact (sub_eq_zero.mp hbc).symm

theorem Thin.pencil [Finite ι] [Infinite K] [FiniteDimensional K V] (h : Thin L U)
    {k : ℕ} (hk : 2 ≤ k) (hd : k ≤ finrank K U) : Pencil L k := by
  obtain ⟨x,_,hx,ht⟩ := h.realize (by omega)
  obtain ⟨y,hy,hout⟩ := findOutside (S := K ∙ x) (T := U)
    (by rw [finrank_span_singleton hx]; omega)
  have hn : ¬ Along K x y := fun e => hout (along_span.mp e)
  exact ⟨x,y,hx,hn,distinct_line hx hn,
    (fiber_extend ht hy).subset fun _ ha e => ha.not_ge (hd.trans (finrank_mono e))⟩

end Gross
