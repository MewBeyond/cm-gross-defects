import Gross.LayerBaer

/-! The quotient by the sum of local kernels and the space of
characters on that quotient. All groups in this file are finite
level objects, independent of arithmetic reciprocity. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

open Module Submodule
variable {R : Type} [CommRing R]

abbrev globalKernel (x : Point R) : Submodule R (Dual R (Point R)) := LinearMap.ker (Dual.eval R (Point R) x)

def localImages (M : M4 R) (i : Four) (s : Bool) :
    Submodule R (Dual R (Point R)) := LinearMap.range (place M i s).dualMap

def sums (M : M4 R) (x : Point R) : Submodule R (Dual R (Point R)) :=
  ⨆ i, ⨆ s, globalKernel x ⊓ localImages M i s

abbrev norms (M : M4 R) (x : Point R) : Submodule R (globalKernel x) :=
  (sums M x).comap (globalKernel x).subtype

abbrev kernelQuotient {V : Type} [AddCommGroup V] [Module R V]
    (S : Submodule R V) := V ⧸ S

abbrev Coin (M : M4 R) (x : Point R) :=
  kernelQuotient (R := R) (V := ↥(globalKernel x)) (norms M x)

lemma sums_le (M : M4 R) (x : Point R) : sums M x ≤ globalKernel x :=
  iSup_le fun _ => iSup_le fun _ => inf_le_left

variable {N : ℕ} [NeZero N] {V : Type} [AddCommGroup V] [Module (ZMod N) V]

lemma eval_criterion [IsReflexive (ZMod N) V] (x y : V) :
    LinearMap.ker (Dual.eval (ZMod N) V x) ≤ LinearMap.ker (Dual.eval (ZMod N) V y) ↔
      ∃ c : ZMod N, y = c • x := by
  rw [factors]
  have h := (evalEquiv (ZMod N) V).injective
  apply exists_congr
  intro c
  rw [← map_smul]
  exact show (evalEquiv (ZMod N) V y = evalEquiv (ZMod N) V (c • x)) ↔ _ from
    h.eq_iff

variable {M : M4 (ZMod N)} {x y : Point (ZMod N)}

theorem sum_annihilator : sums M x ≤ globalKernel y ↔ y ∈ localSpace M x := by
  rw [sums,iSup_le_iff]
  refine forall_congr' fun i => ?_
  rw [iSup_le_iff]
  refine forall_congr' fun s => ?_
  rw [← eval_criterion]
  constructor
  · intro h z hz
    exact h (show (place M i s).dualMap z ∈ globalKernel x ⊓ localImages M i s from
      ⟨hz,z,rfl⟩)
  · rintro h _ ⟨hf,g,rfl⟩
    exact h (show g ∈ LinearMap.ker (Dual.eval _ _ (place M i s x)) from hf)

lemma lift_condition :
    norms M x ≤ LinearMap.ker
      ((Dual.eval (ZMod N) (Point (ZMod N)) y).comp (globalKernel x).subtype) ↔
      y ∈ localSpace M x := by
  rw [← sum_annihilator]
  constructor
  · intro h f hf
    exact h (show (⟨f,sums_le M x hf⟩ : globalKernel x) ∈ norms M x from hf)
  · intro h f hf
    exact h (show f.val ∈ sums M x from hf)

end Gross.Layer
