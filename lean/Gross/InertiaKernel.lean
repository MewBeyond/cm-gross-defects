import Gross.InertiaGrid

/-! The larger exponent at each pair is determined by the other four
generators and the common coordinate. -/

noncomputable section
namespace Gross.Inertia

open Layer Norm Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
variable {R : Type} [CommRing R] (σ : Four → Bool)

variable (m : Submodule R R) (a b : Four → Submodule R R)

def block : Point R →ₗ[R] Out m a := (project m a).comp (grid σ).toLinearMap

def paired := Submodule.span R
  {x : Point R | ∃ (i : Four) (c : R), (c ∈ a i ∧ x = c • inertia i (σ i)) ∨
                         (c ∈ b i ∧ x = c • inertia i (!(σ i)))}

lemma axis_test (i : Four) (c : R) : project m a (c • Norm.axis i) = 0 ↔ c ∈ a i := by
  rw [zero_at]
  constructor
  · intro h
    simpa [Norm.axis,single] using h.2 i
  · intro h
    refine ⟨by simp [Norm.axis],fun j => ?_⟩
    by_cases e : j = i
    · subst j
      simpa [Norm.axis,single] using h
    · simp [Norm.axis,single,e]

lemma plus_test (c : R) : project m a (c • plusAxis) = 0 ↔ c ∈ m := by
  rw [zero_at]
  simp [plusAxis]

lemma twice_test (hu : IsUnit (2:R)) (c : R) : c*2 ∈ m ↔ c ∈ m := by
  obtain ⟨d,hd⟩ := Layer.select_scalar (b := 1) hu
  constructor
  · intro h
    have e : d • (c*2) = c := by rw [smul_eq_mul,mul_left_comm,← hd,mul_one]
    exact e ▸ m.smul_mem d h
  · intro h
    rw [mul_comm]
    exact m.smul_mem _ h

lemma low (i : Four) (c : R) : block σ m a (c • inertia i (σ i)) = 0 ↔ c ∈ a i := by
  change project m a (grid σ _) = 0 ↔ _
  rw [map_smul,left_place,axis_test]

lemma high (hu : IsUnit (2:R)) (i : Four) (c : R) :
    block σ m a (c • inertia i (!(σ i))) = 0 ↔ c ∈ a i ∧ c ∈ m := by
  change project m a (grid σ _) = 0 ↔ _
  rw [map_smul,right_place,smul_sub,smul_smul,zero_at]
  constructor
  · rintro ⟨h,g⟩
    exact ⟨by simpa [Norm.axis,plusAxis,single] using g i,
      (twice_test m hu _).mp (by simpa [Norm.axis,plusAxis] using h)⟩
  · rintro ⟨h,g⟩
    exact ⟨by simpa [plusAxis,Norm.axis] using (twice_test m hu _).mpr g,fun j => by
      by_cases e : j = i
      · subst j
        simpa [Norm.axis,plusAxis,single] using h
      · simp [Norm.axis,plusAxis,single,e]⟩

theorem kernel_eq (hu : IsUnit (2:R)) (h : ∀ i, b i ≤ a i)
    (g : ∀ i, b i ≤ m) (he : ∃ i, b i = m) :
    LinearMap.ker (block σ m a) = paired σ a b := by
  apply le_antisymm
  · let L := paired σ a b
    have ht (i) {c : R} (hc : c ∈ a i) : c • inertia i (σ i) ∈ L :=
      Submodule.subset_span ⟨i,c,Or.inl ⟨hc,rfl⟩⟩
    have hp {c : R} (hc : c ∈ m) : c • plusAxis ∈ L := by
      obtain ⟨i,hi⟩ := he
      have hb : c ∈ b i := hi.symm ▸ hc
      have ho : c • inertia i (!(σ i)) ∈ L :=
        Submodule.subset_span ⟨i,c,Or.inr ⟨hb,rfl⟩⟩
      obtain ⟨d,hd⟩ := Layer.select_scalar (b := 1) hu
      have hw := L.smul_mem d (L.add_mem (ht i (h i hb)) ho)
      rw [← smul_add,sum_places,smul_smul,smul_smul,mul_assoc,mul_left_comm d c,
        ← hd,mul_one] at hw
      exact hw
    intro x hx
    have hz : project m a (grid σ x) = 0 := LinearMap.mem_ker.mp hx
    obtain ⟨hc,hi⟩ := (zero_at m a _).mp hz
    let z := grid σ x
    let v : Point R := z.1 • (plusAxis : Point R) +
      (z.2 i₀ • (inertia i₀ (σ i₀) : Point R) + (z.2 i₁ • (inertia i₁ (σ i₁) : Point R) +
       (z.2 i₂ • (inertia i₂ (σ i₂) : Point R) + (z.2 i₃ • (inertia i₃ (σ i₃) : Point R) + (0 : Point R)))))
    have hv : v ∈ L := L.add_mem (hp hc) (L.add_mem (ht i₀ (hi i₀))
      (L.add_mem (ht i₁ (hi i₁)) (L.add_mem (ht i₂ (hi i₂))
        (L.add_mem (ht i₃ (hi i₃)) L.zero_mem))))
    have e : v = x := by
      apply (grid σ).injective
      simp only [v,map_add,map_smul,plus,left_place,map_zero]
      exact Norm.expand z
    exact e ▸ hv
  · apply Submodule.span_le.mpr
    rintro x ⟨i,c,⟨hc,rfl⟩|⟨hc,rfl⟩⟩
    · exact LinearMap.mem_ker.mpr ((low σ m a i c).mpr hc)
    · exact LinearMap.mem_ker.mpr ((high σ m a hu i c).mpr ⟨h i hc,g i hc⟩)

theorem decomposition (hu : IsUnit (2:R)) (h : ∀ i, b i ≤ a i)
    (g : ∀ i, b i ≤ m) (he : ∃ i, b i = m) :
    Nonempty ((Point R ⧸ paired σ a b) ≃ₗ[R] Out m a) := by
  rw [← kernel_eq σ m a b hu h g he]
  exact ⟨(block σ m a).quotKerEquivOfSurjective
    ((project_surjective m a).comp (grid σ).surjective)⟩

end Gross.Inertia
