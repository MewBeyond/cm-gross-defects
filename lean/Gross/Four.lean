import Gross.Stair

/-! Four local maps in graph coordinates. None of the arguments about
the fibre needs separability of the characteristic polynomial. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K P : Type*} [Field K] [AddCommGroup P] [Module K P]

abbrev Four := Bool × Bool

def chart (T : P →ₗ[K] P) : Four → P × P →ₗ[K] P
  | (false,false) => LinearMap.fst K P P
  | (false,true)  => LinearMap.snd K P P
  | (true,false)  => LinearMap.fst K P P + LinearMap.snd K P P
  | (true,true)   => LinearMap.fst K P P + T.comp (LinearMap.snd K P P)

variable {T : P →ₗ[K] P} {u v r s : P}

theorem chart_mem :
    (r,s) ∈ fiber (chart T) (u,v) ↔
      Along K u r ∧ Along K v s ∧ Along K (u+v) (r+s) ∧
        Along K (u+T v) (r+T s) := by
  constructor
  · intro h
    exact ⟨h (false,false),h (false,true),h (true,false),h (true,true)⟩
  · rintro ⟨h₁,h₂,h₃,h₄⟩ ⟨a,b⟩
    cases a <;> cases b
    · exact h₁
    · exact h₂
    · exact h₃
    · exact h₄

/-- A non-scalar rescaling in the two coordinates forces alignment and
also excludes cancellation in their sum. -/
lemma aligned {a b : K} (hu : u ≠ 0) (h : a ≠ b)
    (ht : Along K (u+v) (a • u+b • v)) : Along K u v ∧ u+v ≠ 0 := by
  obtain ⟨c,hc⟩ := ht
  have he : (b-c) • v = (c-a) • u := by
    rw [smul_add] at hc
    rw [sub_smul,sub_smul,sub_eq_sub_iff_add_eq_add,add_comm (b • v)]
    exact hc
  have hb : b-c ≠ 0 := by
    intro e
    rw [e,zero_smul] at he
    have ha := sub_eq_zero.mp ((smul_eq_zero.mp he.symm).resolve_right hu)
    exact h (ha.symm.trans (sub_eq_zero.mp e).symm)
  refine ⟨⟨(b-c)⁻¹*(c-a),by rw [mul_smul,← he,inv_smul_smul₀ hb]⟩,?_⟩
  intro e
  rw [e,smul_zero] at hc
  have hv : v = -u := eq_neg_of_add_eq_zero_right e
  rw [hv,smul_neg,← sub_eq_add_neg,← sub_smul] at hc
  exact h (sub_eq_zero.mp ((smul_eq_zero.mp hc).resolve_right hu))

def Aligned (T : P →ₗ[K] P) (u v : P) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ Along K u v ∧ u+v ≠ 0 ∧ Along K u (T v) ∧ u+T v ≠ 0

lemma force_aligned (h : (r,s) ∈ fiber (chart T) (u,v))
    (hn : ¬ Along K (u,v) (r,s)) : Aligned T u v := by
  obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,h₃,h₄⟩ := chart_mem.mp h
  have hu : u ≠ 0 := by
    rintro rfl
    exact hn ⟨b,Prod.ext (by simp) rfl⟩
  have hv : v ≠ 0 := by
    rintro rfl
    exact hn ⟨a,Prod.ext rfl (by simp)⟩
  have hab : a ≠ b := by
    rintro rfl
    exact hn ⟨a,rfl⟩
  rw [map_smul] at h₄
  obtain ⟨h₁,h₂⟩ := aligned hu hab h₃
  exact ⟨hu,hv,h₁,h₂,aligned hu hab h₄⟩

lemma align_sum (h : Along K u v) (he : u+v ≠ 0) (a b : K) :
    Along K (u+v) (a • u + b • v) := by
  have hh : Along K u (u+v) := along_span.mpr
    ((K ∙ u).add_mem (mem_span_singleton_self _) (along_span.mp h))
  exact (hh.swap he).trans (along_span.mpr ((K ∙ u).add_mem
    ((K ∙ u).smul_mem a (mem_span_singleton_self _))
    ((K ∙ u).smul_mem b (along_span.mp h))))

def plane (K : Type*) [Field K] [Module K P] (u v : P) : K × K →ₗ[K] P × P where
  toFun z := (z.1 • u,z.2 • v)
  map_add' _ _ := Prod.ext (add_smul _ _ _) (add_smul _ _ _)
  map_smul' _ _ := Prod.ext (mul_smul _ _ _) (mul_smul _ _ _)

theorem Aligned.plane_eq (h : Aligned T u v) :
    fiber (chart T) (u,v) = LinearMap.range (plane K u v) := by
  apply le_antisymm
  · rintro ⟨p,q⟩ hp
    obtain ⟨⟨a,rfl⟩,⟨b,rfl⟩,_⟩ := chart_mem.mp hp
    exact ⟨(a,b),rfl⟩
  · rintro _ ⟨⟨a,b⟩,rfl⟩
    obtain ⟨_,_,h₃,h₄,h₅,h₆⟩ := h
    change (a • u,b • v) ∈ fiber (chart T) (u,v)
    rw [chart_mem,map_smul]
    exact ⟨⟨a,rfl⟩,⟨b,rfl⟩,align_sum h₃ h₄ a b,align_sum h₅ h₆ a b⟩

theorem chart_one (h : Aligned T u v) : defect (chart T) (u,v) = 1 := by
  have hi : Function.Injective (plane K u v) := by
    intro a b he
    exact Prod.ext (smul_left_injective K h.1 (congrArg Prod.fst he))
      (smul_left_injective K h.2.1 (congrArg Prod.snd he))
  rw [defect,h.plane_eq,LinearMap.finrank_range_of_inj hi]
  simp [Module.finrank_prod]

theorem chart_zero [FiniteDimensional K P] (hx : (u,v) ≠ 0) (h : ¬ Aligned T u v) :
    defect (chart T) (u,v) = 0 := by
  apply (defect_zero_iff hx).mpr
  rintro ⟨r,s⟩ hm
  by_contra hn
  exact h (force_aligned hm hn)

/-- A projective parameter t on the line associated to an eigenvector.
The use of u ≠ 0 already removes the point at infinity. -/
def Admissible (l t : K) : Prop := t ≠ 0 ∧ 1+t ≠ 0 ∧ 1+t*l ≠ 0

def OnEigenline (T : P →ₗ[K] P) (u v : P) : Prop :=
  u ≠ 0 ∧ ∃ l t : K, T u = l • u ∧ v = t • u ∧ Admissible l t

lemma noncancel (hu : u ≠ 0) (t : K) : u + t • u ≠ 0 ↔ 1+t ≠ 0 := by
  rw [← one_smul K u,smul_smul,mul_one,← add_smul]
  simp [hu]

theorem aligned_iff : Aligned T u v ↔ OnEigenline T u v := by
  constructor
  · rintro ⟨hu,hv,⟨t,rfl⟩,he,⟨b,hb⟩,hf⟩
    have ht : t ≠ 0 := fun e => hv (by rw [e,zero_smul])
    rw [map_smul] at hb
    rw [map_smul,hb] at hf
    refine ⟨hu,t⁻¹*b,t,by rw [mul_smul,← hb,inv_smul_smul₀ ht],rfl,ht,
      (noncancel hu _).mp he,?_⟩
    rw [← mul_assoc,mul_inv_cancel₀ ht,one_mul]
    exact (noncancel hu _).mp hf
  · rintro ⟨hu,l,t,hl,rfl,ht,ht',ht''⟩
    rw [Aligned,map_smul,hl,← mul_smul]
    exact ⟨hu,smul_ne_zero ht hu,⟨t,rfl⟩,(noncancel hu t).mpr ht',
      ⟨t*l,rfl⟩,(noncancel hu _).mpr ht''⟩

theorem four_formula [FiniteDimensional K P] (T : P →ₗ[K] P) (u v : P)
    (hx : (u,v) ≠ 0) :
    defect (chart T) (u,v) = if OnEigenline T u v then 1 else 0 := by
  split
  · exact chart_one (aligned_iff.mpr ‹_›)
  · exact chart_zero hx (mt aligned_iff.mp ‹_›)

end Gross
