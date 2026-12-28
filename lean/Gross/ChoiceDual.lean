import Gross.ChoiceRows

/-! Exact duality for block lines. No genericity, rank or ground-field assumption on the data. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I G : Type} [Field K] [AddCommGroup G] [Module K G]
    {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable [Fintype I] [FiniteDimensional K G] [∀ i, FiniteDimensional K (E i)]

variable (π : (Π i, E i) →ₗ[K] G)

def feasible (k : ℕ) : Prop :=
  ∃ U : Submodule K (Π i, E i), U ≤ LinearMap.ker π ∧ Lines U ∧ finrank K U = k

lemma upper {k : ℕ} (h : feasible π k) :
    k ≤ Fintype.card I ∧
    ∃ Y : Submodule K (Dual K G), ProperRows π Y ∧
      finrank K Y = finrank K G + k - Fintype.card I := by
  obtain ⟨U,hU,hl,rfl⟩ := h
  obtain ⟨v,hv,hr⟩ := frames hl
  let f := π.comp (frame K v)
  let W := (LinearMap.ker f).map (frame K v)
  have hu : U ≤ W := by
    intro x hx
    obtain ⟨c,hc⟩ := hr hx
    refine ⟨c,LinearMap.mem_ker.mpr ?_,hc⟩
    change π (frame K v c) = 0
    rw [hc]
    exact LinearMap.mem_ker.mp (hU hx)
  have h1 := (finrank_mono hu).trans (Submodule.finrank_map_le _ _)
  have h2 := f.finrank_range_add_finrank_ker
  rw [finrank_pi] at h2
  have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq (LinearMap.range f)
  obtain ⟨Y,hY,he⟩ := shrink (LinearMap.range f).dualAnnihilator
    (finrank K G + finrank K U - Fintype.card I) (by omega)
  refine ⟨by omega,Y,(proper_iff π Y).mpr ⟨v,hv,(range_perp π Y v).mp ?_⟩,he⟩
  exact le_dualAnnihilator_iff_le_dualCoannihilator.mp hY

lemma lower {k : ℕ} {Y : Submodule K (Dual K G)} (h : ProperRows π Y)
    (hd : finrank K G + k ≤ Fintype.card I + finrank K Y) :
    feasible π k := by
  obtain ⟨v,hv,hr⟩ := (proper_iff π Y).mp h
  let f := π.comp (frame K v)
  let q := (frame K v).comp (LinearMap.ker f).subtype
  have hi : Injective q := (frame_injective hv).comp Subtype.val_injective
  have hq : k ≤ finrank K (LinearMap.range q) := by
    have h1 := finrank_mono ((range_perp π Y v).mpr hr)
    have h2 := f.finrank_range_add_finrank_ker
    rw [finrank_pi] at h2
    have h3 := Subspace.finrank_add_finrank_dualCoannihilator_eq Y
    rw [LinearMap.finrank_range_of_inj hi]
    change finrank K (LinearMap.range f) ≤ _ at h1
    omega
  obtain ⟨U,hs,he⟩ := shrink (LinearMap.range q) _ hq
  refine ⟨U,?_,?_,he⟩
  · intro x hx
    obtain ⟨c,rfl⟩ := hs hx
    exact c.property
  · intro i
    refine ⟨v i,hv i,fun x hx => ?_⟩
    obtain ⟨c,rfl⟩ := hs hx
    exact ⟨c.val i,rfl⟩

theorem dual_test {k : ℕ} :
    feasible π k ↔ ∃ Y : Submodule K (Dual K G), ProperRows π Y ∧
        finrank K Y = finrank K G + k - Fintype.card I := by
  refine ⟨fun h' => (upper π h').2,?_⟩
  rintro ⟨Y,hy,hd⟩
  exact lower π hy (by omega)

end Gross.Choice
