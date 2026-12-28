import Gross.ChartDifferential
import Gross.Grow

/-! Extending selected slope coordinates by normalized vector coordinates. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Submodule Finset

theorem select {S V K : Type} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (U : Submodule K V) (f : V →ₗ[K] (S → K))
    (R : Finset S) (q m : ℕ) (hn : m+q ≤ finrank K U)
    (test : ∀ W : Submodule K V, W ≤ U → (∀ v ∈ W, ∀ i ∈ R, f v i = 0) →
      finrank K W ≤ m) :
    ∃ (J : Finset S) (W : Submodule K V), J ⊆ R ∧ #J = q ∧
      finrank K W + q = finrank K U ∧ (∀ v, v ∈ W ↔ v ∈ U ∧ ∀ i ∈ J, f v i = 0) := by
  induction q with
  | zero => exact ⟨∅,U,empty_subset _,rfl,rfl,fun _ => by simp⟩
  | succ q ih =>
    obtain ⟨J,W,hj,hs,hw,he⟩ := ih (by omega)
    have hu : W ≤ U := fun v hv => ((he v).mp hv).1
    obtain ⟨v,hv,i,hi,hf⟩ : ∃ v ∈ W, ∃ i ∈ R, f v i ≠ 0 := by
      by_contra! h
      have := test W hu h
      omega
    have hni : i ∉ J := fun h => hf (((he v).mp hv).2 i h)
    let g := (LinearMap.proj i).comp f
    let T : Submodule K V := W ⊓ LinearMap.ker g
    have hl : T < W := lt_of_le_not_ge inf_le_left fun h =>
      hf (LinearMap.mem_ker.mp (h hv).2)
    have hlt := Submodule.finrank_lt_finrank_of_lt hl
    have hc := cut_budget g W
    rw [Module.finrank_self] at hc
    change finrank K W ≤ finrank K T+1 at hc
    refine ⟨insert i J,T,insert_subset hi hj,by rw [card_insert_of_notMem hni,hs],by omega,?_⟩
    intro y
    change (y ∈ W ∧ g y = 0) ↔ _
    rw [he]
    simp only [g,LinearMap.comp_apply,LinearMap.proj_apply,Finset.forall_mem_insert]
    tauto

variable {X Y S T K : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
  [NontriviallyNormedField K] {p : S} {f : (X → K) → Y → K}
  {a b : (X → K) → S → K} {x : X → K}

theorem Tangent.select (t : Tangent p f a b x T) (u v : ℕ)
    (hd : Fintype.card X = Fintype.card Y + (u+v)) (hv : Fintype.card T ≤ v) :
    ∃ A B : Finset S, #A = u ∧ #B = v ∧ p ∉ B ∧
      ∀ y, t.data y = 0 → (∀ i ∈ A, t.slope y i = 0) →
        (∀ i ∈ B, t.vec y i = 0) → y = 0 := by
  let U := LinearMap.ker t.data.toLinearMap
  have he : finrank K U = u+v := by
    have h := t.data.toLinearMap.finrank_range_add_finrank_ker
    have h' : LinearMap.range t.data.toLinearMap = ⊤ := LinearMap.range_eq_top.mpr t.onto
    rw [h',finrank_top,finrank_pi,finrank_pi,hd] at h
    exact Nat.add_left_cancel h
  have ht (W : Submodule K (X → K)) (h : W ≤ U)
      (hn : ∀ y ∈ W, ∀ i ∈ (univ : Finset S), t.slope y i = 0) :
      finrank K W ≤ Fintype.card T := by
    let g := t.label.comp W.subtype
    have hi : Function.Injective g := by
      apply LinearMap.ker_eq_bot.mp
      apply eq_bot_iff.mpr
      intro y hy
      exact (Submodule.mem_bot K).mpr (Subtype.ext (t.unique y.val (h y.2)
        (funext fun i => hn y y.2 i (mem_univ _)) (LinearMap.mem_ker.mp hy)))
    have h' := (LinearMap.range g).finrank_le
    rwa [LinearMap.finrank_range_of_inj hi,finrank_pi] at h'
  obtain ⟨A,W,_,ha,hw,hm⟩ :=
    Gross.Spectrum.select U t.slope.toLinearMap univ u (Fintype.card T) (by omega) ht
  have ht' (D : Submodule K (X → K)) (h : D ≤ W)
      (hn : ∀ y ∈ D, ∀ i ∈ univ.erase p, t.vec y i = 0) : finrank K D ≤ 0 := by
    suffices D = ⊥ by rw [this,finrank_bot]
    apply eq_bot_iff.mpr
    intro y hy
    refine (Submodule.mem_bot K).mpr (t.detect y ((hm y).mp (h hy)).1 (funext fun i => ?_))
    by_cases e : i = p
    · rw [e,t.anchor]; rfl
    exact hn y hy i (mem_erase.mpr ⟨e,mem_univ _⟩)
  obtain ⟨B,D,hb,hb',hd',hd''⟩ :=
    Gross.Spectrum.select W t.vec.toLinearMap (univ.erase p) v 0 (by omega) ht'
  have hD : D = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  exact ⟨A,B,ha,hb',fun h => (mem_erase.mp (hb h)).1 rfl,fun y h h' h'' =>
    (Submodule.mem_bot K).mp (hD ▸ ((hd'' y).mpr ⟨(hm y).mpr ⟨h,h'⟩,h''⟩))⟩

end Gross.Spectrum
