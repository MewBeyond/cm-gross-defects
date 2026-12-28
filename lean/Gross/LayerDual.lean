import Gross.LayerEvaluation

/-! Exact sequence for finite cyclic layers. The scalar lift uses
Baer's criterion. The kernel of restriction is the span of x. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Module Submodule
variable {N : ℕ} [NeZero N]
  (M : M4 (ZMod N)) (x : Point (ZMod N))

def pairing (x : Point (ZMod N)) :
    Point (ZMod N) →ₗ[ZMod N] Dual (ZMod N) (globalKernel x) :=
  ((globalKernel x).subtype.dualMap).comp (Dual.eval (ZMod N) (Point (ZMod N)))

theorem pairing_surjective : Surjective (pairing x) := by
  intro χ
  obtain ⟨t,ht⟩ := (extend_scalars N).extension_property (globalKernel x).subtype
    (globalKernel x).subtype_injective χ
  obtain ⟨y,rfl⟩ := (evalEquiv (ZMod N) (Point (ZMod N))).surjective t
  rw [evalEquiv_apply] at ht
  exact ⟨y,ht⟩

theorem pairing_ker : LinearMap.ker (pairing x) = span (ZMod N) {x} := by
  ext y
  rw [LinearMap.mem_ker,mem_span_singleton]
  have h : (∃ c : ZMod N, c • x = y) ↔ globalKernel x ≤ globalKernel y :=
    (exists_congr fun _ => eq_comm).trans (eval_criterion x y).symm
  rw [h]
  constructor
  · intro he f hf
    exact LinearMap.congr_fun he ⟨f,hf⟩
  · intro he
    exact LinearMap.ext fun f => he f.property

theorem duality : Nonempty (CoinDual M x ≃ₗ[ZMod N] Dual (ZMod N) (Coin M x)) :=
  dual_from_pairing (pairing x) (localSpace M x) (norms M x)
    (fun _ => lift_condition) (pairing_surjective x) _ (pairing_ker x)

theorem primal (hc : IsAddCyclic (CoinDual M x)) :
    IsAddCyclic (Coin M x) ∧ Nat.card (Coin M x) = Nat.card (CoinDual M x) := by
  obtain ⟨e⟩ := duality M x
  haveI : IsAddCyclic (Dual (ZMod N) (Coin M x)) :=
    isAddCyclic_of_injective e.symm.toLinearMap.toAddMonoidHom e.symm.injective
  rw [Nat.card_congr e.toEquiv]
  exact cyclic_reflection

theorem primal_zero (h : Subsingleton (CoinDual M x)) : Subsingleton (Coin M x) := by
  obtain ⟨e⟩ := duality M x
  constructor
  intro a b
  apply sub_eq_zero.mp
  apply separates (N := N)
  intro f
  obtain ⟨y,rfl⟩ := e.surjective f
  rw [h.elim y 0,map_zero,LinearMap.zero_apply]

end Gross.Layer
