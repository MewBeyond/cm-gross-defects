import Gross.ExpKernel

/-! Numerical Schanuel in logarithm coordinates. The arguments can
be arbitrary nonzero elements since taking powers of their unit parts
puts the logarithms in the convergence disk. -/

noncomputable section
namespace Gross.Exponential

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {p : ℕ} [Fact p.Prime] {L : Normalized p}

/-- The numerical assertion in inverse coordinates. -/
structure Schanuel (L : Normalized p) : Prop where
  graph : ∀ (J : Type) [Fintype J] (a : J → ℚ_[p]), (∀ i, a i ≠ 0) →
    LinearIndependent ℚ (L.value ∘ a) →
    Costs ℚ (Sum.elim a (L.value ∘ a)) (Fintype.card J)

/-- In particular Log follows, with no need to assume it twice. -/
theorem Schanuel.weak (H : Schanuel L) : WeakLogs L where
  independent J inst a ha hb hi := by
    apply Costs.independent
    intro S _ g hg
    apply H.graph J a ha hi S g
    rintro (i|i)
    · exact include_alg (hb i)
    · exact hg i

/-- The tuple x consists of logarithms of algebraic inputs. -/
def AlgebraicLogs {S : Type} (L : Normalized p) (x : S → ℚ_[p]) : Prop :=
  ∀ i, ∃ a : ℚ_[p], a ≠ 0 ∧ IsAlgebraic ℚ a ∧ L.value a = x i

variable {S T : Type} [Fintype S] [Fintype T]
    {x : S → ℚ_[p]} {y : T → ℚ_[p]}

theorem mixed (H : Schanuel L) (hx : AlgebraicLogs L x)
    (hi : LinearIndependent ℚ x) (hy : ∀ j, y j ≠ 0)
    (ht : AlgebraicIndependent ℚ y) :
    Costs ℚ (Sum.elim x (Sum.elim y (L.value ∘ y))) (Fintype.card S + Fintype.card T) := by
  choose a ha hb he using hx
  have eq : L.value ∘ a = x := funext he
  rw [← eq] at hi ⊢
  have h := H.graph (S ⊕ T) (Sum.elim a y) (Sum.rec ha hy) (separate ha hb hi hy ht)
  rw [Fintype.card_sum] at h
  intro U _ g hg
  apply h U g
  rintro ((i|i)|(i|i))
  · exact include_alg (hb i)
  · exact hg (.inr (.inl i))
  · exact hg (.inl i)
  · exact hg (.inr (.inr i))

/-- A lower bound on the number of parameters in simultaneous presentations,
allowing an arbitrary finite tuple y of nonzero outputs. -/
def Lower {S : Type} (L : Normalized p) (F : Type) [Field F] [Algebra F ℚ_[p]]
    (x : S → ℚ_[p]) (n : ℕ) : Prop :=
  ∀ (J U : Type) [Fintype J] [Fintype U] (y : J → ℚ_[p]) (g : U → ℚ_[p]),
    (∀ j, y j ≠ 0) →
    (∀ i, Sum.elim x (L.value ∘ y) i ∈ known F (Set.range y ∪ Set.range g)) →
    n ≤ Fintype.card U

end Gross.Exponential
