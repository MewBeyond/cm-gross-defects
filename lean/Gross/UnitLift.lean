import Gross.FrameLift
import Gross.Characters

/-! The augmented last equation removes the constant direction. -/

noncomputable section
namespace Gross
namespace Frame

open PadicInt OcticData Matrix
set_option autoImplicit false

def assemble {K : Type} (x : Fin 3 → K) (s : K) : Four → K
  | (false,false) => x 0
  | (false,true) => x 1
  | (true,false) => x 2
  | (true,true) => s

def row4 (xs : List ℤ) : Vec :=
  (xs.getD 0 0,xs.getD 1 0,xs.getD 2 0,xs.getD 3 0)

def augmented (d : Table) : Square :=
  (row4 (d.units.getD 0 []),row4 (d.units.getD 1 []),row4 (d.units.getD 2 []),(0,0,0,1))

variable {p : ℕ} [Fact p.Prime]

def UnitMatches (d : Table) (U : (Four → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p])) : Prop :=
  ∃ A : M4 ℤ_[p], toZMod.mapMatrix A = large p (augmented d) ∧
    ∀ s, atField A *ᵥ s = assemble (U s) (s (true,true))

theorem plus_rank {d : Table} {U : (Four → ℚ_[p]) →ₗ[ℚ_[p]] (Fin 3 → ℚ_[p])}
    (hu : UnitMatches d U) (hn : ∀ t, U (fun _ => t) = 0)
    (hd : IsUnit (large p (augmented d))) : PlusRank U := by
  obtain ⟨A,hA,he⟩ := hu
  rw [← hA] at hd
  have hq : IsUnit (atField A) := (unit_lift hd).map
    (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]).mapMatrix
  have hi := Matrix.mulVec_injective_iff_isUnit.mpr hq
  intro s hs
  have hc : s = fun _ => s (true,true) := hi (by rw [he,he,hs,hn])
  exact ⟨_,fun i => congrFun hc i⟩

theorem witnessed {K D : Type} [CommRing K] [Fintype D] [DecidableEq D]
    (A B : Matrix D D K) (h : ∀ i j, (A * B) i j = (1 : Matrix D D K) i j) : IsUnit A :=
  (Matrix.isUnit_iff_isUnit_det A).mpr (Matrix.isUnit_det_of_right_inverse (Matrix.ext h))

end Frame
end Gross
