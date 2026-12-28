import Mathlib.Algebra.CharZero.Infinite
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
Local character restrictions.  Membership in a span retains the vanishing
condition at a prime with trivial decomposition group.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W]

/-- The origin has only the origin on its span. -/
def Along (K : Type*) [Field K] [Module K W] (x y : W) : Prop :=
  ∃ a : K, y = a • x

lemma Along.refl (x : W) : Along K x x := ⟨1, (one_smul _ _).symm⟩

lemma Along.swap {x y : W} (h : Along K x y) (hy : y ≠ 0) : Along K y x := by
  obtain ⟨a, rfl⟩ := h
  have ha : a ≠ 0 := fun e => hy (by rw [e, zero_smul])
  exact ⟨a⁻¹, (inv_smul_smul₀ ha x).symm⟩

lemma Along.trans {x y z : W} (h : Along K x y) (g : Along K y z) : Along K x z := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  exact ⟨b*a, (mul_smul _ _ _).symm⟩

@[simp] lemma along_zero (x : W) : Along K 0 x ↔ x = 0 := by simp [Along]

lemma along_span {x y : W} : Along K x y ↔ y ∈ K ∙ x := by
  simp only [Along, mem_span_singleton, eq_comm]

variable (L : ι → V →ₗ[K] W)

/-- The preimage of the kernel in the localization description, before
factoring out the character defining the extension. -/
def fiber (x : V) : Submodule K V where
  carrier := {y | ∀ i, Along K (L i x) (L i y)}
  zero_mem' := fun i => ⟨0, by simp⟩
  add_mem' := by
    intro y z hy hz i
    obtain ⟨a, ha⟩ := hy i
    obtain ⟨b, hb⟩ := hz i
    exact ⟨a+b, by rw [map_add,ha,hb,add_smul]⟩
  smul_mem' := by
    intro a y hy i
    obtain ⟨b, hb⟩ := hy i
    exact ⟨a*b, by rw [map_smul,hb,mul_smul]⟩

variable {L} {x y : V} {U : Submodule K V}

lemma mem_fiber : y ∈ fiber L x ↔ ∀ i, Along K (L i x) (L i y) := Iff.rfl

lemma self_mem (L : ι → V →ₗ[K] W) (x : V) : x ∈ fiber L x := fun _ => .refl _

lemma line_le (L : ι → V →ₗ[K] W) (x : V) : (K ∙ x) ≤ fiber L x :=
  (span_singleton_le_iff_mem _ _).mpr (self_mem L x)

def defect (L : ι → V →ₗ[K] W) (x : V) : ℕ := finrank K (fiber L x) - 1

lemma size_fiber [FiniteDimensional K V] (L : ι → V →ₗ[K] W) (hx : x ≠ 0) :
    finrank K (fiber L x) = defect L x + 1 := by
  have h := finrank_mono (line_le L x)
  rw [finrank_span_singleton hx] at h
  exact (Nat.sub_add_cancel h).symm

lemma defect_zero_iff [FiniteDimensional K V] (hx : x ≠ 0) :
    defect L x = 0 ↔ ∀ y ∈ fiber L x, Along K x y := by
  constructor
  · intro h y hy
    have eq := Submodule.eq_of_le_of_finrank_eq (line_le L x)
      (by rw [finrank_span_singleton hx, size_fiber L hx, h, zero_add])
    exact along_span.mpr (eq.symm ▸ hy : y ∈ K ∙ x)
  · intro h
    have eq := le_antisymm (line_le L x) (fun y hy => along_span.mp (h y hy))
    rw [defect, ← eq, finrank_span_singleton hx]

/-- A subspace whose image at every specified place has dimension at most one. -/
def Thin (L : ι → V →ₗ[K] W) (U : Submodule K V) : Prop :=
  ∀ i, ∃ w : W, ∀ x ∈ U, Along K w (L i x)

lemma thin_fiber (L : ι → V →ₗ[K] W) (x : V) : Thin L (fiber L x) :=
  fun i => ⟨L i x, fun _ h => h i⟩

lemma avoid_zero {x y : W} (h : x ≠ 0 ∨ y ≠ 0) :
    {a : K | x + a • y = 0}.Finite := by
  refine Set.Subsingleton.finite ?_
  intro a ha b hb
  change x + a • y = 0 at ha
  change x + b • y = 0 at hb
  have hy : y ≠ 0 := by
    intro e
    rw [e, smul_zero, add_zero] at ha
    exact h.elim (· ha) (· e)
  have t : (a-b) • y = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel (ha.trans hb.symm)
  exact sub_eq_zero.mp ((smul_eq_zero.mp t).resolve_right hy)

lemma fiber_extend [Finite ι] (h : U ≤ fiber L x) (hy : y ∈ U) :
    {a : K | ¬ U ≤ fiber L (x + a • y)}.Finite := by
  classical
  have H : ∀ i, {a : K | L i x ≠ 0 ∧ L i (x + a • y) = 0}.Finite := by
    intro i
    by_cases hi : L i x = 0
    · simp [hi]
    · exact (avoid_zero (K := K) (y := L i y) (Or.inl hi)).subset
        fun a ha => by simpa using ha.2
  apply (Set.finite_iUnion H).subset
  intro a ha
  by_contra hn
  apply ha
  intro z hz i
  by_cases hi : L i x = 0
  · have hzero : L i z = 0 := (along_zero _).mp (hi ▸ h hz i : Along K 0 (L i z))
    exact ⟨0,by rw [hzero,zero_smul]⟩
  have hi' : L i (x+a • y) ≠ 0 := fun e => hn (Set.mem_iUnion.mpr ⟨i,hi,e⟩)
  exact ((show Along K (L i x) (L i (x+a • y)) from
    (fiber L x).add_mem (self_mem L x) ((fiber L x).smul_mem a (h hy)) i).swap hi').trans (h hz i)

end Gross
