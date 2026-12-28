import Gross.LocalDen
import Gross.TraceBound

/-! A trace proof of the root-of-unity test allowing p-power
denominators and checking integrality at each displayed embedding. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue Module LinearMap
open scoped Classical
set_option autoImplicit false

def powers : PowerBasis ℚ FieldK := AdjoinRoot.powerBasis irreducible.ne_zero

abbrev Slot := Fin powers.dim

lemma basis_val (i : Slot) : powers.basis i = α^i.val := by
  rw [PowerBasis.coe_basis]
  rfl

variable {p : ℕ} [Fact p.Prime] {d : Table}

theorem finite_order (h : CheckedRoots p d) (s : Separate p d)
    {x : FieldK} (hx : x ≠ 0) (hd : HasDen p x)
    (hl : ∀ j, ‖embedding h j x‖ = 1)
    (hc : ∀ σ : FieldK →ₐ[ℚ] ℂ, ‖σ x‖ = 1) : ∃ k : ℕ, 0 < k ∧ x^k = 1 := by
  have ht (n : ℕ) (i : Slot) : ∃ a : ℤ, (a:ℚ) = Algebra.trace ℚ FieldK (x^n * powers.basis i) := by
    apply local_trace h s
    · rw [basis_val]
      exact (hd.pow n).mul (HasDen.int p (integral_root.pow _))
    · intro j
      rw [basis_val,map_mul,map_pow,map_pow,image_root,norm_mul,norm_pow,norm_pow,hl,one_pow,
        one_mul]
      exact pow_le_one₀ (norm_nonneg _) (PadicInt.norm_le_one _)
  exact TraceTest.finite_order powers hx hc ht

end Gross.OcticField
