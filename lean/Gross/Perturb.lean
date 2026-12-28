import Gross.Selections
import Gross.Closure

/-! Small nonzero changes of local coordinates over a dense subfield. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Submodule Filter
open scoped Topology

variable {X Y K : Type} [Fintype X] [Fintype Y] [NontriviallyNormedField K]
  [CompleteSpace K] {L : Subfield K} {x : X → K}

theorem small_shear (hd : Dense (L : Set K))
    {f g : (X → K) → Y → K} {A B : (X → K) →L[K] (Y → K)}
    (h : HasStrictFDerivAt f A x) (e : HasStrictFDerivAt g B x)
    (hi : ∀ v, A v = 0 → v = 0)
    (hs : Fintype.card X = Fintype.card Y) :
    ∃ t ∈ L, t ≠ 0 ∧
      map (fun v => f v - t • g v) (𝓝 x) = 𝓝 (f x - t • g x) := by
  let n := Fintype.card Y
  let P := fun t : K => A - t • B
  have hp : Continuous P := continuous_const.sub (continuous_id.smul continuous_const)
  have ho : IsOpen {t : K | (↑n : Cardinal) ≤ (P t).toLinearMap.rank} :=
    (isOpen_setOf_nat_le_rank (𝕜 := K) (E := X → K) (F := Y → K) n).preimage hp
  have ha : Function.Injective A.toLinearMap := by
    apply LinearMap.ker_eq_bot.mp
    exact eq_bot_iff.mpr fun v hv => (Submodule.mem_bot K).mpr (hi v (LinearMap.mem_ker.mp hv))
  have hz : (↑n : Cardinal) ≤ (P 0).toLinearMap.rank := by
    rw [show P 0 = A by ext v i; simp [P]]
    change _ ≤ Module.rank K (LinearMap.range A.toLinearMap)
    rw [← Module.finrank_eq_rank,Nat.cast_le,LinearMap.finrank_range_of_inj ha,finrank_pi,hs]
  obtain ⟨t,ht,hk⟩ := (hd.diff_finite (Set.finite_singleton 0)).exists_mem_open ho ⟨0,hz⟩
  change (↑n : Cardinal) ≤ Module.rank K (LinearMap.range (P t).toLinearMap) at hk
  rw [← Module.finrank_eq_rank,Nat.cast_le] at hk
  refine ⟨t,ht.1,ht.2,(h.sub (e.const_smul t)).map_nhds_eq_of_surj ?_⟩
  apply Submodule.eq_top_of_finrank_eq
  exact le_antisymm (Submodule.finrank_le _) (by rw [finrank_pi]; exact hk)

end Gross.Spectrum
