import Gross.RootDegree
import Gross.RootRadical

/-! Finite exact expressions over algebraic constants and their logarithms. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {α : Type} [Fintype α]
    {E D : IntermediateField ℚ K} {v : α → K} {L : K → K} {w : K}

/-- Polynomial steps are charged their degree. A radical or an analytic
step is recorded with a zero. All intermediate fields are generated
exactly by the output of one step over the preceding field. -/
inductive Operation (L : K → K) (E : IntermediateField ℚ K) (w : K) : ℕ → Prop where
  | poly (p : Polynomial E) (hp : p ≠ 0) (hw : Polynomial.aeval w p = 0) :
      Operation L E w p.natDegree
  | radical (n : ℤ) (hn : n ≠ 0) (hw : w^n ∈ E) : Operation L E w 0
  | analytic (x : K) (hx : x ≠ 0) (ha : Pair L E x w) : Operation L E w 0

inductive Tower (L : K → K) :
    IntermediateField ℚ K → List ℕ → IntermediateField ℚ K → Prop where
  | empty (E) : Tower L E [] E
  | more {E w d ds D} : Operation L E w d → Tower L (extend E w) ds D → Tower L E (d :: ds) D

omit [Fintype α] in
theorem operation_effect [IsAlgClosed K] (H : Input L) (h : State L E)
    (hv : ∀ i, IsAlgebraic E (v i)) {d : ℕ} (o : Operation L E w d) :
    State L (extend E w) ∧
    Permutation.Step (groupOf v E) (groupOf v (extend E w)) d := by
  have e := step_extend E w
  cases o with
  | poly p hp hw =>
    exact ⟨algebraic h ⟨p,hp,hw⟩ e,Or.inr (polynomial_index p hp hw)⟩
  | radical n hn hw =>
    exact ⟨algebraic h (alg_field.mpr (of_zpow hn (known_mem ℚ hw))) e,
      Or.inl (radical_action h.toConstants hn hw)⟩
  | analytic x hx ha =>
    obtain ⟨s,hq⟩ := analytic H h e hx ha
    refine ⟨s,Or.inl ?_⟩
    rcases hq with ht|⟨n,hn,hw⟩
    · intro g hg k hk
      exact regular_action hv ht ((groupOf v E).mul_mem
        ((groupOf v E).mul_mem ((groupOf v E).mul_mem hg hk) ((groupOf v E).inv_mem hg))
        ((groupOf v E).inv_mem hk))
    exact radical_action h.toConstants hn hw

omit [Fintype α] in
theorem to_chain [IsAlgClosed K] (H : Input L) (h : State L E)
    (hv : ∀ i, IsAlgebraic E (v i)) {ds : List ℕ} (t : Tower L E ds D) :
    Permutation.Chain (groupOf v E) ds (groupOf v D) := by
  induction t with
  | empty => exact .last _
  | @more E w d ds D o _ ih =>
    obtain ⟨h',q⟩ := operation_effect H h hv o
    refine .next q (ih h' ?_)
    intro i
    exact alg_field.mpr (known_mono (step_extend E w).le (alg_field.mp (hv i)))

/-- The obstruction for an arbitrary labeled algebraic problem, with a
base field algebraic over the logarithms and containing the constants.
It includes any fixed initial labels by enlarging that field. -/
theorem tower_schedule [IsAlgClosed K] [DecidableEq α] (H : Input L)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (hv : ∀ i, IsAlgebraic E (v i)) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E)
    {ds : List ℕ} (t : Tower L E ds D)
    {m : ℕ} (hc : 39 + m ≤ Fintype.card α) (ha : Fintype.card α ≤ 42)
    (s : Finset α) (hm : m ≤ s.card) (hf : ∀ i ∈ s, v i ∈ D) :
    Permutation.Schedule (Fintype.card α) m ds :=
  Permutation.block_costs (to_chain H (initial h he) hv t) hg hc ha s hm
    (fun i h' => fixed_label hi (hf i h'))

/-- Under a cap of 42 all paid blocks in the lower bound have size one. -/
theorem tower_costs [IsAlgClosed K] [DecidableEq α] (H : Input L)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (hv : ∀ i, IsAlgebraic E (v i)) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E)
    {ds : List ℕ} (t : Tower L E ds D) (cap : ∀ d ∈ ds, d ≤ 42)
    {m : ℕ} (hc : 39 + m ≤ Fintype.card α) (ha : Fintype.card α ≤ 42)
    (s : Finset α) (hm : m ≤ s.card) (hf : ∀ i ∈ s, v i ∈ D) :
    Permutation.Ordered (Fintype.card α) m ds :=
  Permutation.ordered_costs (to_chain H (initial h he) hv t) cap hg hc ha s hm
    (fun i h' => fixed_label hi (hf i h'))

end Gross.LogTower
