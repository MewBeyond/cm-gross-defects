import Gross.RootTower
import Gross.RootDisk

/-! The uncapped assertion for finite expressions, starting with the numerical hypothesis on its disk. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {α : Type} [Fintype α] {E D : IntermediateField ℚ K}
    {v : α → K} {L : K → K}

/-- For the applications take prime p, the normalized valuation, the
local exponential, and the normalized logarithm. The abstract deduction
works for any data satisfying the two explicit hypotheses. -/
theorem disk_schedule [IsAlgClosed K] [DecidableEq α]
    {p : ℕ} {v₀ : K → ℚ} {ex : K → K}
    (hd : DiskLaws p v₀ ex L) (ps : Numerical p v₀ ex)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (hv : ∀ i, IsAlgebraic E (v i)) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E)
    {ds : List ℕ} (t : Tower L E ds D)
    {m : ℕ} (hc : 39 + m ≤ Fintype.card α) (ha : Fintype.card α ≤ 42)
    (s : Finset α) (hm : m ≤ s.card) (hf : ∀ i ∈ s, v i ∈ D) :
    Permutation.Schedule (Fintype.card α) m ds :=
  tower_schedule (from_disk hd ps) h he hv hi hg t hc ha s hm hf

end Gross.LogTower
