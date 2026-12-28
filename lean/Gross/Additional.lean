import Gross.Marginals

/-! Independent marked coordinates are charged in addition to the cost of both rank conditions. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Submodule Finset CrossBlock

variable {S Z K F R : Type} [Fintype S] [Fintype Z] [Fintype R]
  [Field K] [Field F] [Algebra F K]

theorem joint_extra (B C : Matrix (S ⊕ Z) S K) (d v : S → K) (q : R → S)
    (h : AlgebraicIndependent F (Sum.elim (entries B C) (fun i => v (q i))))
    (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B d) (hne : ∀ j, v j ≠ 0)
    (hk : 1 ≤ finrank K (solution B d)) :
    let k := finrank K (solution B d)
    let t := finrank K (solution C d)
    Costs F (Sum.elim d v) (Fintype.card S + (price k t (Fintype.card Z) - k) + Fintype.card R) := by
  dsimp only
  have hu := Bilateral.gap B C d hc
  have j := (reading B C d hc v hv hne hk hu).2
  exact (j.mark (fun i => v (q i)) (fun _ h' i => h' (.inr (q i)))).cost h

end Gross.Spectrum
