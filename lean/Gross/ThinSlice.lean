import Gross.Levels

/-! A complement of the marked line inside the exterior kernel.
The second closure test on the complement is a test on two vectors. -/

noncomputable section
namespace Gross.Slice

open Module Submodule
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {K V I : Type} [Field K] [AddCommGroup V] [Module K V]
  {L : I → V →ₗ[K] K × K} {x : V} {U C : Submodule K V}

def Split (L : I → V →ₗ[K] K × K) (x : V) (C : Submodule K V) : Prop :=
  (K ∙ x) ⊔ C = relaxed L x ∧ (K ∙ x) ⊓ C = ⊥

lemma inside (hx : x ∈ U) (hu : Thin L U) : U ≤ relaxed L x := by
  intro y hy
  apply mem_relaxed.mpr
  intro i
  obtain ⟨w,h⟩ := hu i
  by_cases hi : L i x = 0
  · simp [hi]
  exact cross (((h x hx).swap hi).trans (h y hy))

lemma extend (hc : U ≤ relaxed L x) (hu : Thin L U) :
    Thin L ((K ∙ x) ⊔ U) := by
  intro i
  have h : ∃ w, Along K w (L i x) ∧ ∀ y ∈ U, Along K w (L i y) := by
    by_cases hi : L i x = 0
    · obtain ⟨w,hw⟩ := hu i
      exact ⟨w,⟨0,hi.trans (zero_smul K w).symm⟩,hw⟩
    exact ⟨L i x,.refl _,fun y hy => of_cross hi (mem_relaxed.mp (hc hy) i)⟩
  obtain ⟨w,hx,hw⟩ := h
  have he : (K ∙ x) ⊔ U ≤ (K ∙ w).comap (L i) := sup_le
    ((span_singleton_le_iff_mem _ _).mpr (along_span.mp hx))
    (fun y hy => along_span.mp (hw y hy))
  exact ⟨w,fun _ hz => along_span.mpr (he hz)⟩

variable [FiniteDimensional K V]

theorem reduce (hx : x ≠ 0) (h : Split L x C) (n : ℕ) :
    OnThin L x (n+1) ↔ ∃ U : Submodule K V, U ≤ C ∧ Thin L U ∧ n ≤ finrank K U := by
  have hc : C ≤ relaxed L x := le_sup_right.trans h.1.le
  have he := (K ∙ x).finrank_sup_add_finrank_inf_eq C
  rw [h.1,h.2,finrank_bot,finrank_span_singleton hx] at he
  constructor
  · rintro ⟨U,hu,ht,hn⟩
    have hr := finrank_mono (sup_le (inside hu ht) hc)
    have hv := U.finrank_sup_add_finrank_inf_eq C
    refine ⟨U ⊓ C,inf_le_right,?_,by omega⟩
    intro i
    obtain ⟨w,hw⟩ := ht i
    exact ⟨w,fun y hy => hw y hy.1⟩
  rintro ⟨U,hu,ht,hn⟩
  have hz : (K ∙ x) ⊓ U = ⊥ :=
    le_bot_iff.mp ((inf_le_inf_left _ hu).trans h.2.le)
  have hv := (K ∙ x).finrank_sup_add_finrank_inf_eq U
  rw [hz,finrank_bot,finrank_span_singleton hx] at hv
  exact ⟨_,mem_sup_left (mem_span_singleton_self x),extend (hu.trans hc) ht,by omega⟩

def Plane (L : I → V →ₗ[K] K × K) (C : Submodule K V) : Prop :=
  ∃ u ∈ C, ∃ v ∈ C, u ≠ 0 ∧ ¬ Along K u v ∧
      ∀ i, (L i u).1 * (L i v).2 = (L i u).2 * (L i v).1

theorem three (hx : x ≠ 0) (h : Split L x C) :
    OnThin L x 3 ↔ Plane L C := by
  rw [show (3:ℕ) = 2+1 from rfl,reduce hx h]
  constructor
  · rintro ⟨U,hc,ht,hn⟩
    obtain ⟨u,hu,hu0⟩ := findOutside (S := ⊥) (T := U) (by rw [finrank_bot]; omega)
    have hz : u ≠ 0 := fun h => hu0 (by rw [h]; exact zero_mem _)
    obtain ⟨v,hv,hv0⟩ := findOutside (S := K ∙ u) (T := U)
      (by rw [finrank_span_singleton hz]; omega)
    exact ⟨u,hc hu,v,hc hv,hz,fun e => hv0 (along_span.mp e),
      mem_relaxed.mp (inside hu ht hv)⟩
  rintro ⟨u,hu,v,hv,hz,hn,hp⟩
  exact ⟨_,sup_le ((span_singleton_le_iff_mem _ _).mpr hu)
    ((span_singleton_le_iff_mem _ _).mpr hv),span_thin (mem_relaxed.mpr hp),two_span hz hn⟩

section Local

variable {F T : Type} [NontriviallyNormedField F] [CompleteSpace F] [ProperSpace F]
  [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T] [Fintype I]
  {A : I → T →ₗ[F] F × F} {z : T} {D : Submodule F T}

theorem test (hs : Separates A) (hz : z ≠ 0) (h : Split A z D) :
    z ∈ closure {v | v ≠ 0 ∧ 2 ≤ defect A v} ↔ Plane A D := by
  rw [levels A hs z 2,three hz h]

end Local
end Gross.Slice
