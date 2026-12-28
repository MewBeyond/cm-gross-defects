import Gross.Wedge
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! The closed determinantal test. All statements are on the punctured
vector space so that no convention at the vertex is needed. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K V W ι : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [Fintype ι]

omit [CompleteSpace K] [FiniteDimensional K V] in
theorem cofinite_limit {S : Set V} (x y : V)
    (h : {a : K | x + a • y ∉ S}.Finite) : x ∈ closure S := by
  have hd := dense_univ.diff_finite h
  let f : K → V := fun a => x + a • y
  have hf : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
  have hs : Set.univ \ {a : K | x + a • y ∉ S} ⊆ f ⁻¹' closure S :=
    fun _ ha => subset_closure (not_not.mp ha.2)
  have ht := closure_minimal hs (isClosed_closure.preimage hf) (hd 0)
  change x + (0 : K) • y ∈ closure S at ht
  simpa using ht

variable (L : ι → V →ₗ[K] K × K)

theorem wedge_closed : IsClosed {x | 2 ≤ finrank K (relaxed L x)} := by
  let f : V →ₗ[K] (V →L[K] (ι → K)) :=
    LinearMap.toContinuousLinearMap.toLinearMap.comp (wedge L)
  have ho : IsOpen {x : V | (↑(finrank K V - 1) : Cardinal) ≤
      (f x : V →ₗ[K] (ι → K)).rank} :=
    (isOpen_setOf_nat_le_rank (𝕜 := K) (E := V) (F := ι → K) (finrank K V - 1)).preimage
      f.continuous_of_finiteDimensional
  rw [← isOpen_compl_iff]
  convert ho using 1
  ext x
  change (¬ 2 ≤ finrank K (LinearMap.ker (wedge L x))) ↔
    (↑(finrank K V - 1) : Cardinal) ≤ Module.rank K (LinearMap.range (wedge L x))
  rw [← Module.finrank_eq_rank, Nat.cast_le]
  have := (wedge L x).finrank_range_add_finrank_ker
  omega

theorem closure_iff (x : V) (hx : x ≠ 0) :
    x ∈ closure (exceptional L) ↔ 2 ≤ finrank K (relaxed L x) := by
  constructor
  · exact fun h => closure_minimal (fun y hy =>
      hy.2.trans (finrank_mono (relax L y))) (wedge_closed L) h
  · intro h
    obtain ⟨y,_,he⟩ := ((wedge_test hx).mp h).cofinite hx
    exact cofinite_limit x y he

variable {N : ι → V →ₗ[K] W} {x y : V}

omit [CompleteSpace K] [FiniteDimensional K V] in
theorem limit_of_nested (hy : y ∈ fiber N x) :
    y ∈ closure {v | fiber N v = fiber N x} := by
  apply cofinite_limit (K := K) y x
  have h := same_generic hy
  apply ((h.image (fun a : K => a⁻¹)).union (Set.finite_singleton (0:K))).subset
  intro t ht
  by_cases h0 : t = 0
  · exact Or.inr h0
  refine Or.inl ⟨t⁻¹,?_,inv_inv t⟩
  intro he
  have ha : Along K (y+t • x) (x+t⁻¹ • y) :=
    ⟨t⁻¹, by rw [smul_add,inv_smul_smul₀ h0,add_comm]⟩
  have hb : Along K (x+t⁻¹ • y) (y+t • x) :=
    ⟨t, by rw [smul_add,smul_inv_smul₀ h0,add_comm]⟩
  exact ht ((le_antisymm (nested (same_on_line hb))
    (nested (same_on_line ha))).trans he)

omit [CompleteSpace K] in
theorem all_levels (h : Separates N) (hx : x ≠ 0) (m : ℕ) (hm : m < defect N x) :
    ∃ y ≠ 0, defect N y = m ∧ y ∈ closure {v | v ≠ 0 ∧ defect N v = defect N x} := by
  obtain ⟨y,_,hy,_,hmem,_,hd,_⟩ := staircase h hx m hm
  refine ⟨y,hy,hd,closure_mono ?_ (limit_of_nested hmem)⟩
  intro v hv
  change fiber N v = fiber N x at hv
  refine ⟨?_,by rw [defect,hv]; rfl⟩
  intro he
  have hz : x ∈ fiber N v := hv.symm ▸ self_mem N x
  rw [he,fiber_zero h] at hz
  exact hx hz

end Gross
