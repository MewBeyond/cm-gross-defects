import Gross.Local
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Two blocks, including the axes where dropping an equation changes the answer. -/

noncomputable section
namespace Gross.Duo

open scoped Classical
open Module Submodule
set_option autoImplicit false

variable {K U V G : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup V] [Module K V] [AddCommGroup G] [Module K G]

/-- The two maps take values in the same space of relations. -/
abbrev joint (A : U →ₗ[K] G) (B : V →ₗ[K] G) : Submodule K (U × V) :=
  LinearMap.ker (A.coprod B)

/-- Pad the two local targets by zeros. -/
def loc (A : U →ₗ[K] G) (B : V →ₗ[K] G) : Bool → joint A B →ₗ[K] U × V
  | false => (((LinearMap.fst K U V).prod 0).comp (joint A B).subtype)
  | true => (((0 : U × V →ₗ[K] U).prod (LinearMap.snd K U V)).comp (joint A B).subtype)

/-- On a silent block the wedge condition imposes no equation. -/
def wedge (A : U →ₗ[K] G) (B : V →ₗ[K] G) (x : joint A B) : Submodule K (U × V) :=
  joint A B ⊓ (if x.val.1 = 0 then ⊤ else K ∙ x.val.1).prod
    (if x.val.2 = 0 then ⊤ else K ∙ x.val.2)

variable {A : U →ₗ[K] G} {B : V →ₗ[K] G}

lemma relation (x : joint A B) : A x.val.1 + B x.val.2 = 0 := x.property

lemma two_spans (x y : joint A B) :
    y ∈ fiber (loc A B) x ↔ Along K x.val.1 y.val.1 ∧ Along K x.val.2 y.val.2 := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := h false
    obtain ⟨b,hb⟩ := h true
    exact ⟨⟨a,congrArg Prod.fst ha⟩,⟨b,congrArg Prod.snd hb⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    intro i
    cases i
    · exact ⟨a,Prod.ext ha (show a • (0 : V) = 0 from smul_zero a).symm⟩
    · exact ⟨b,Prod.ext (show b • (0 : U) = 0 from smul_zero b).symm hb⟩

theorem coupled (x : joint A B) (h : A x.val.1 ≠ 0) :
    fiber (loc A B) x = K ∙ x := by
  refine le_antisymm ?_ (line_le _ _)
  intro y hy
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := (two_spans x y).mp hy
  have e := relation y
  rw [ha,hb,map_smul,map_smul] at e
  have f : (a-b) • A x.val.1 = 0 := by
    have u := congrArg (fun t => b • t) (relation x)
    simp only [smul_add,smul_zero] at u
    rw [sub_smul,sub_eq_zero]
    exact add_right_cancel (e.trans u.symm)
  obtain rfl : a = b := sub_eq_zero.mp ((smul_eq_zero.mp f).resolve_right h)
  exact along_span.mp ⟨a,Subtype.ext (Prod.ext ha hb)⟩

theorem separated (x : joint A B) (h : A x.val.1 = 0) :
    (fiber (loc A B) x).map (joint A B).subtype =
      (K ∙ x.val.1).prod (K ∙ x.val.2) := by
  have h' := relation x
  rw [h,zero_add] at h'
  apply le_antisymm
  · rintro _ ⟨y,hy,rfl⟩
    have hs := (two_spans x y).mp hy
    exact ⟨along_span.mp hs.1,along_span.mp hs.2⟩
  · intro z hz
    have hn : Along K x.val.1 z.1 ∧ Along K x.val.2 z.2 :=
      ⟨along_span.mpr hz.1,along_span.mpr hz.2⟩
    have hj : A z.1 + B z.2 = 0 := by
      obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := hn
      rw [ha,hb,map_smul,map_smul,h,h',smul_zero,smul_zero,add_zero]
    exact ⟨⟨z,hj⟩,(two_spans x _).mpr hn,rfl⟩

def parts (P : Submodule K U) (Q : Submodule K V) : P.prod Q ≃ₗ[K] P × Q where
  toFun z := (⟨z.val.1,z.property.1⟩,⟨z.val.2,z.property.2⟩)
  invFun z := ⟨(z.1.val,z.2.val),z.1.property,z.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable [FiniteDimensional K U] [FiniteDimensional K V]

lemma dimensions (P : Submodule K U) (Q : Submodule K V) :
    finrank K (P.prod Q) = finrank K P + finrank K Q := by
  rw [(parts P Q).finrank_eq,Module.finrank_prod]

theorem value (x : joint A B) :
    defect (loc A B) x = if A x.val.1 = 0 ∧ x.val.1 ≠ 0 ∧ x.val.2 ≠ 0 then 1 else 0 := by
  unfold defect
  by_cases h : A x.val.1 = 0
  · rw [(Submodule.equivMapOfInjective _ (joint A B).subtype_injective
      (fiber (loc A B) x)).finrank_eq,
        separated x h,dimensions]
    by_cases hl : x.val.1 = 0
    · by_cases hr : x.val.2 = 0
      · rw [span_singleton_eq_bot.mpr hl,span_singleton_eq_bot.mpr hr,finrank_bot,finrank_bot]
        simp [hl]
      · rw [finrank_span_singleton hr]
        simp [hl]
    · rw [finrank_span_singleton hl]
      by_cases hr : x.val.2 = 0
      · simp [hr]
      · rw [finrank_span_singleton hr]
        simp [h,hl,hr]
  · have hx : x ≠ 0 := by
      rintro rfl
      exact h (map_zero A)
    rw [coupled x h,finrank_span_singleton hx]
    simp [h]

omit [FiniteDimensional K U] [FiniteDimensional K V] in
lemma left_axis (x : joint A B) (h : x.val.1 ≠ 0) (e : x.val.2 = 0) :
    wedge A B x = (K ∙ x.val.1).prod (LinearMap.ker B) := by
  have ha := relation x
  rw [e,map_zero,add_zero] at ha
  unfold wedge
  rw [if_neg h,if_pos e]
  ext z
  change (A z.1 + B z.2 = 0 ∧ z.1 ∈ (K ∙ x.val.1) ∧ z.2 ∈ (⊤ : Submodule K V)) ↔
    z.1 ∈ (K ∙ x.val.1) ∧ B z.2 = 0
  by_cases t : z.1 ∈ K ∙ x.val.1
  · obtain ⟨a,he⟩ := along_span.mpr t
    have hz : A z.1 = 0 := by rw [he,map_smul,ha,smul_zero]
    simp [hz,t]
  · simp [t]

omit [FiniteDimensional K U] [FiniteDimensional K V] in
lemma right_axis (x : joint A B) (e : x.val.1 = 0) (h : x.val.2 ≠ 0) :
    wedge A B x = (LinearMap.ker A).prod (K ∙ x.val.2) := by
  have hb := relation x
  rw [e,map_zero,zero_add] at hb
  unfold wedge
  rw [if_pos e,if_neg h]
  ext z
  change (A z.1 + B z.2 = 0 ∧ z.1 ∈ (⊤ : Submodule K U) ∧ z.2 ∈ K ∙ x.val.2) ↔
    A z.1 = 0 ∧ z.2 ∈ K ∙ x.val.2
  by_cases t : z.2 ∈ K ∙ x.val.2
  · obtain ⟨b,he⟩ := along_span.mpr t
    have hz : B z.2 = 0 := by rw [he,map_smul,hb,smul_zero]
    simp [hz,t]
  · simp [t]

theorem boundary (x : joint A B) :
    (x.val.1 ≠ 0 → x.val.2 = 0 →
      defect (loc A B) x = 0 ∧ finrank K (wedge A B x) = 1 + finrank K (LinearMap.ker B)) ∧
    (x.val.1 = 0 → x.val.2 ≠ 0 →
      defect (loc A B) x = 0 ∧ finrank K (wedge A B x) = 1 + finrank K (LinearMap.ker A)) := by
  constructor
  · intro h e
    rw [value,left_axis x h e,dimensions,finrank_span_singleton h]
    simp [e]
  · intro e h
    rw [value,right_axis x e h,dimensions,finrank_span_singleton h]
    simp [e,add_comm]

theorem existence :
    (∃ x : joint A B, x ≠ 0 ∧ defect (loc A B) x = 1) ↔
      (∃ u ≠ 0, A u = 0) ∧ (∃ v ≠ 0, B v = 0) := by
  constructor
  · rintro ⟨x,_,h⟩
    rw [value] at h
    split at h
    · rename_i hx
      have he := relation x
      rw [hx.1,zero_add] at he
      exact ⟨⟨_,hx.2.1,hx.1⟩,⟨_,hx.2.2,he⟩⟩
    · contradiction
  · rintro ⟨⟨u,hu,he⟩,⟨v,hv,hf⟩⟩
    have hj : A u + B v = 0 := by rw [he,hf,add_zero]
    let x : joint A B := ⟨(u,v),hj⟩
    refine ⟨x,fun t => hu (congrArg (fun z : joint A B => z.val.1) t),?_⟩
    exact (value x).trans (if_pos ⟨he,hu,hv⟩)

lemma dimension [FiniteDimensional K G] (h : Function.Surjective A) :
    finrank K (LinearMap.ker A) = finrank K U - finrank K G := by
  have he := A.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr h,finrank_top] at he
  omega

end Gross.Duo
