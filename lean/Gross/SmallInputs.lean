import Mathlib.Data.Rat.Encodable
import Gross.Correlation
import Mathlib.Algebra.AlgebraicCard

/-! Independence over all auxiliary logarithms of smaller degree, given
simultaneous valuation data for finite lists. -/

noncomputable section
namespace Gross.Degree

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {I J : Type} [Fintype I] [DecidableEq I]

/-- B may contain ordinary units or the larger family of elements
with valuation zero at every prime over p. -/
def Inputs (p d : ℕ) [Fact p.Prime] (B : Set ℚ_[p]) :=
  {x : ℚ_[p] // x ≠ 0 ∧ IsAlgebraic ℚ x ∧ (x ∈ B ∨ (minpoly ℚ x).natDegree < 2*d)}

def values (L : Normalized p) (d : ℕ) (B : Set ℚ_[p]) (x : Inputs p d B) :=
  L.value x.val

def base (L : Normalized p) (d : ℕ) (B : Set ℚ_[p]) :=
  IntermediateField.adjoin ℚ (Set.range (values L d B))

/-- The equalities of valuations use inverse group elements. Take E inside
the local field, Ω a normal closure, and σ the restrictions of its
automorphisms. The functional v(g) is the valuation after the inverse
automorphism, divided by a common nonzero scaling factor. -/
structure Record (L : Normalized p) (R : Matrix I I ℚ_[p]) (B : Set ℚ_[p])
    (u : J → Inputs p (Fintype.card I) B) where
  E : Type
  [field : Field E]
  [nf : NumberField E]
  e : E →ₐ[ℚ] ℚ_[p]
  G : Type
  [grp : Group G]
  [fg : Fintype G]
  action : Action G I
  Ω : Type
  [omegaField : Field Ω]
  [omegaZero : CharZero Ω]
  σ : G → E →ₐ[ℚ] Ω
  v : G → Multiples E →+ ℚ
  constantAt : ∃ r, ∀ g, v g (rationalPrime p E) = r
  a : I × I → Multiples E
  test : ∀ g q, v g (a q) = action.ρ g q.2 q.1
  realize : ∀ q : I × I, R q.1 q.2 = fieldLog L e (a q)
  b : J → Multiples E
  localize : ∀ j, (u j).val = localValue e (b j)
  neutral : ∀ j, (u j).val ∈ B → ∀ g, v g (b j) = 0
  respect : ∀ j g h, σ g ((b j).toMul : E) = σ h ((b j).toMul : E) →
    ∀ t, v (g⁻¹*t) (b j) = v (h⁻¹*t) (b j)

variable {L : Normalized p} {R : Matrix I I ℚ_[p]} {B : Set ℚ_[p]}

theorem finite_inputs [Fintype J] (H : WeakLogs L)
    (u : J → Inputs p (Fintype.card I) B)
    (q : Record L R B u)
    (hi : LinearIndependent ℚ (values L (Fintype.card I) B ∘ u)) :
    AlgebraicIndependent ℚ (Sum.elim (fun i : I × I => R i.1 i.2)
      (values L (Fintype.card I) B ∘ u)) := by
  letI := q.field
  letI := q.nf
  letI := q.grp
  letI := q.fg
  letI := q.omegaField
  letI := q.omegaZero
  have hb (j : J) : vanishes q.action (fun g => q.v g (q.b j)) := by
    rcases (u j).property.2.2 with hz|hd
    · simp only [q.neutral j hz]
      exact constant q.action 0
    · rw [q.localize j,localValue,minpoly.algHom_eq q.e q.e.injective] at hd
      exact small q.action q.σ _ _ hd (q.respect j)
  have hp : vanishes q.action (fun g => q.v g (rationalPrime p q.E)) := by
    obtain ⟨t,ht⟩ := q.constantAt
    simp only [ht]
    exact constant q.action t
  have e : values L (Fintype.card I) B ∘ u = fieldLog L q.e ∘ q.b := by
    funext j
    simp only [Function.comp_apply,values,q.localize]
    rfl
  rw [e] at hi ⊢
  let d := Sum.elim q.a q.b
  have hl : LinearIndependent ℚ (fieldLog L q.e ∘ d) :=
    independent q.action (kernel L q.e) q.v hp q.a q.test q.b hb hi
  have he : Sum.elim (fun i : I × I => R i.1 i.2) (fieldLog L q.e ∘ q.b) =
      L.value ∘ (localValue q.e ∘ d) := by
    funext i
    cases i with
    | inl i => exact q.realize i
    | inr => rfl
  rw [he]
  exact H.independent _ _ (fun i => local_ne q.e (d i)) (fun _ =>
    (isAlgebraic_algHom_iff q.e q.e.injective).mpr (Algebra.IsAlgebraic.isAlgebraic _)) hl

lemma span_adjoin {s t : Set ℚ_[p]} (h : span ℚ s ≤ span ℚ t) :
    IntermediateField.adjoin ℚ s ≤ IntermediateField.adjoin ℚ t := by
  let U := (IntermediateField.adjoin ℚ t).toSubalgebra.toSubmodule
  have le : span ℚ t ≤ U := span_le.mpr (IntermediateField.subset_adjoin ℚ t)
  exact IntermediateField.adjoin_le_iff.mpr fun _ hx => le (h (subset_span hx))

def Presented (L : Normalized p) (R : Matrix I I ℚ_[p]) (B : Set ℚ_[p]) :=
  ∀ (J : Type) [Fintype J] (u : J → Inputs p (Fintype.card I) B), Nonempty (Record L R B u)

theorem low_generic (H : WeakLogs L) (D : Presented L R B) :
    Generic (base L (Fintype.card I) B) R := by
  let y := values L (Fintype.card I) B
  obtain ⟨J,f,_,hs,hi⟩ := exists_linearIndependent' ℚ y
  have e : base L (Fintype.card I) B =
      IntermediateField.adjoin ℚ (Set.range (y ∘ f)) :=
    le_antisymm (span_adjoin hs.ge) (span_adjoin hs.le)
  rw [e]
  apply extend_scalars
  intro s ht
  letI := ht.fintype
  let u : s → Inputs p (Fintype.card I) B := fun j => f j.val
  obtain ⟨q⟩ := D s u
  exact finite_inputs H u q (hi.comp ((↑) : s → J) Subtype.val_injective)

theorem base_countable (L : Normalized p) (d : ℕ) (B : Set ℚ_[p]) :
    Countable (base L d B) := by
  let T := {x : ℚ_[p] | IsAlgebraic ℚ x}
  letI : Countable T := (Algebraic.countable ℚ ℚ_[p]).to_subtype
  let f : Inputs p d B → T := fun x => ⟨x.val,x.property.2.1⟩
  haveI : Countable (Inputs p d B) :=
    Function.Injective.countable (f := f) (fun _ _ h => Subtype.ext (congrArg (fun x : T => x.val) h))
  apply Cardinal.mk_le_aleph0_iff.mp
  apply (IntermediateField.cardinalMk_adjoin_le ℚ (Set.range (values L d B))).trans
  exact sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range _).le_aleph0) le_rfl

omit [DecidableEq I] in
/-- At the endpoint, membership needs only presentations by logarithms
of algebraic elements of the indicated degree. -/
lemma endpoint (x : ℚ_[p]) (hx : x ≠ 0) (ha : IsAlgebraic ℚ x)
    (hd : (minpoly ℚ x).natDegree ≤ 2*Fintype.card I) (b : ℚ) :
    (b : ℚ_[p]) * L.value x ∈
      IntermediateField.adjoin ℚ {u | ∃ z : ℚ_[p], z ≠ 0 ∧ IsAlgebraic ℚ z ∧
        (minpoly ℚ z).natDegree ≤ 2*Fintype.card I ∧ L.value z = u} := by
  apply mul_mem
  · exact SubfieldClass.ratCast_mem _ _
  exact IntermediateField.subset_adjoin ℚ _ (show L.value x ∈ _ from ⟨x,hx,ha,hd,rfl⟩)

end Gross.Degree
