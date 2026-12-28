import Gross.LayerScalars
import Mathlib.Algebra.Module.Injective
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Self-injectivity of finite residue rings, separation, and the
cyclic case of biduality from the annihilator calculation. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Module
variable {N : ℕ} [NeZero N] {E : Type} [AddCommGroup E] [Module (ZMod N) E]

lemma extend_scalars (N : ℕ) [NeZero N] : Module.Baer (ZMod N) (ZMod N) := by
  intro I g
  have h : LinearMap.ker I.subtype ≤ LinearMap.ker g := by
    rw [LinearMap.ker_eq_bot.mpr I.subtype_injective]
    exact bot_le
  obtain ⟨c,hc⟩ := (factors _ _).mp h
  exact ⟨c • LinearMap.id,fun x hx => by rw [hc]; rfl⟩

theorem separates {x : E} (h : ∀ f : Dual (ZMod N) E, f x = 0) : x = 0 := by
  let u := LinearMap.toSpanSingleton (ZMod N) E x
  haveI : IsAddCyclic (LinearMap.ker u) :=
    isAddCyclic_of_injective (LinearMap.ker u).subtype.toAddMonoidHom
      (LinearMap.ker u).subtype_injective
  obtain ⟨a,ha⟩ := IsAddCyclic.exists_zsmul_surjective (G := LinearMap.ker u)
  have hunit : a.val ∣ (1 : ZMod N) := by
    apply annihilator
    intro t ht
    let v : ZMod N →ₗ[ZMod N] ZMod N := t • LinearMap.id
    have hv : LinearMap.ker u ≤ LinearMap.ker v := by
      intro b hb
      obtain ⟨n,he⟩ := ha ⟨b,hb⟩
      have he' : n • a.val = b := congrArg Subtype.val he
      rw [LinearMap.mem_ker,← he',map_zsmul,show v a.val = 0 from ht,smul_zero]
    let w := ((LinearMap.ker u).liftQ v hv).comp u.quotKerEquivRange.symm.toLinearMap
    obtain ⟨f,hf⟩ := (extend_scalars N).extension_property
      (LinearMap.range u).subtype (LinearMap.range u).subtype_injective w
    have hh : f (u 1) = w ⟨u 1,1,rfl⟩ := LinearMap.congr_fun hf ⟨u 1,1,rfl⟩
    dsimp only [w,LinearMap.comp_apply,LinearEquiv.coe_coe] at hh
    rw [LinearMap.quotKerEquivRange_symm_apply_image,
      show u 1 = x from one_smul _ _,h f] at hh
    exact hh.symm
  obtain ⟨c,hc⟩ := hunit
  have he : a.val • x = 0 := a.property
  calc
    x = (1 : ZMod N) • x := (one_smul _ _).symm
    _ = c • (a.val • x) := by rw [hc,mul_comm,MulAction.mul_smul]
    _ = 0 := by rw [he,smul_zero]

theorem cyclic_reflection [IsAddCyclic (Dual (ZMod N) E)] :
    IsAddCyclic E ∧ Nat.card E = Nat.card (Dual (ZMod N) E) := by
  obtain ⟨f,hf⟩ := IsAddCyclic.exists_zsmul_surjective (G := Dual (ZMod N) E)
  have hi : Injective f := by
    intro x y h
    apply sub_eq_zero.mp
    apply separates (N := N)
    intro g
    obtain ⟨n,rfl⟩ := hf g
    change n • f (x-y) = 0
    rw [map_sub,h,sub_self,smul_zero]
  have hc : IsAddCyclic E := isAddCyclic_of_injective f.toAddMonoidHom hi
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_zsmul_surjective (G := E)
  let v := Dual.eval (ZMod N) E x
  have hj : Injective v := by
    intro g k he
    ext y
    obtain ⟨n,rfl⟩ := hx y
    rw [map_zsmul,map_zsmul,show g x = k x from he]
  have hr : LinearMap.range f = LinearMap.range v := by
    ext z
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨n,rfl⟩ := hx y
      exact ⟨n • f,by rw [map_zsmul,map_zsmul]; rfl⟩
    · rintro ⟨g,rfl⟩
      obtain ⟨n,rfl⟩ := hf g
      exact ⟨n • x,by rw [map_zsmul,map_zsmul]; rfl⟩
  refine ⟨hc,?_⟩
  rw [Nat.card_congr (LinearEquiv.ofInjective f hi).toEquiv,hr]
  exact (Nat.card_congr (LinearEquiv.ofInjective v hj).toEquiv).symm

end Gross.Layer
