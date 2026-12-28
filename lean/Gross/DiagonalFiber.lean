import Gross.Diagonal

/-! Changing the local coordinates preserves every span condition,
including the zero span. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue Module
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d) (L : Normalized p)

theorem finite_diagonal : FiniteDimensional ℚ_[p] (diagonal h) :=
  Module.Finite.of_surjective (realizeLocal h (LogLimit.normalized p))
    (realize_bijective h (LogLimit.normalized p)).2

lemma span_iff (a b : ℚ_[p] × ℚ_[p]) :
    Along ℚ_[p] (Local.pair L a) (Local.pair L b) ↔ Along ℚ_[p] a b := by
  constructor
  · rintro ⟨u,hu⟩
    exact ⟨u,Local.pair_injective L (hu.trans (map_smul _ _ _).symm)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨u,map_smul _ _ _⟩

lemma in_fiber (u v : space h L) :
    localEquiv h L v ∈ fiber (component h) (localEquiv h L u) ↔
      v ∈ fiber (restrictions h L) u := by
  rw [mem_fiber,mem_fiber]
  exact forall_congr' fun i => span_iff L (u.val i) (v.val i)

lemma fiber_map (u : space h L) :
    (fiber (restrictions h L) u).map (localEquiv h L).toLinearMap =
      fiber (component h) (localEquiv h L u) := by
  apply le_antisymm
  · rintro _ ⟨v,hv,rfl⟩
    exact (in_fiber h L u v).mpr hv
  · intro y hy
    obtain ⟨v,rfl⟩ := (localEquiv h L).surjective y
    exact ⟨v,(in_fiber h L u v).mp hy,rfl⟩

theorem local_defect (u : space h L) :
    defect (component h) (localEquiv h L u) = defect (restrictions h L) u := by
  rw [defect,defect,← fiber_map]
  exact congrArg (fun n : ℕ => n-1) ((localEquiv h L).finrank_map_eq _)

theorem local_kernel (u : space h L) (hu : u ≠ 0) :
    finrank ℚ_[p] (LinearMap.ker (localization (component h) (localEquiv h L u))) =
      defect (restrictions h L) u := by
  letI := finite_diagonal h
  rw [quotient_formula _ _ ((map_ne_zero_iff _ (localEquiv h L).injective).mpr hu),
    local_defect]

end Gross.OcticField
