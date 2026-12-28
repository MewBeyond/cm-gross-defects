import Gross.ChoiceLines

/-! Selecting a local line is equivalent to a proper dual image. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I G : Type} [Field K] [AddCommGroup G] [Module K G]
    {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable (π : (Π i, E i) →ₗ[K] G) (Y : Submodule K (Dual K G))

lemma annihilates (i : I) (v : E i) :
    v ∈ (rows π Y i).dualCoannihilator ↔ ∀ y ∈ Y, y (col π i v) = 0 := by
  rw [mem_dualCoannihilator]
  constructor
  · intro h y hy
    exact h _ ⟨_,hy,rfl⟩
  · rintro h _ ⟨y,hy,rfl⟩
    exact h y hy

lemma proper_iff [∀ i, FiniteDimensional K (E i)] :
    ProperRows π Y ↔ ∃ v : Π i, E i, (∀ i, v i ≠ 0) ∧
      ∀ i, ∀ y ∈ Y, y (col π i (v i)) = 0 := by
  constructor
  · intro h
    have aux (i) : ∃ v : E i, v ≠ 0 ∧ ∀ y ∈ Y, y (col π i v) = 0 := by
      have ht := Subspace.finrank_add_finrank_dualCoannihilator_eq (rows π Y i)
      have := h i
      obtain ⟨v,hv,hne⟩ := findOutside (S := (⊥ : Submodule K (E i)))
        (T := (rows π Y i).dualCoannihilator) (by
          rw [finrank_bot]
          omega)
      exact ⟨v,by simpa using hne,(annihilates π Y i v).mp hv⟩
    choose v hn hv using aux
    exact ⟨v,hn,hv⟩
  · rintro ⟨v,hn,hv⟩ i
    have h := (annihilates π Y i (v i)).mpr (hv i)
    have ht := Subspace.finrank_add_finrank_dualCoannihilator_eq (rows π Y i)
    have hd : 0 < finrank K (rows π Y i).dualCoannihilator := by
      rw [Module.finrank_pos_iff_exists_ne_zero]
      exact ⟨⟨_,h⟩,fun he => hn i (congrArg Subtype.val he)⟩
    omega

lemma range_perp [Fintype I] (v : Π i, E i) :
    LinearMap.range (π.comp (frame K v)) ≤ Y.dualCoannihilator ↔
      ∀ i, ∀ y ∈ Y, y (col π i (v i)) = 0 := by
  constructor
  · intro h i y hy
    have hcol : col π i (v i) ∈ LinearMap.range (π.comp (frame K v)) := by
      refine ⟨Pi.single i 1,?_⟩
      rw [LinearMap.comp_apply,frame_single]
      rfl
    exact ((mem_dualCoannihilator _).mp (h hcol)) y hy
  · rintro h _ ⟨c,rfl⟩
    rw [mem_dualCoannihilator]
    intro y hy
    rw [LinearMap.comp_apply,frame_sum,map_sum]
    simp [fun i => h i y hy]

lemma bound [FiniteDimensional K G] (i : I) :
    finrank K (rows π Y i) ≤ finrank K Y :=
  Submodule.finrank_map_le _ _

end Gross.Choice
