import Gross.RootSetDegree
import Gross.RootBudget

/-! A preserved unordered pair splits after adjoining its difference. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {E : IntermediateField ℚ K} {x y z w : K}

def Swaps (E : IntermediateField ℚ K) (a b : K) : Prop :=
  ∀ σ, Over E σ → (σ a = a ∧ σ b = b) ∨ (σ a = b ∧ σ b = a)

lemma midpoint (hp : x+y ∈ E) (hm : x-y ∈ E) : x ∈ E ∧ y ∈ E := by
  have h2 : (2:K) ∈ E := by simp
  constructor
  · rw [show x = ((x+y)+(x-y))/2 by ring]
    exact E.div_mem (E.add_mem hp hm) h2
  rw [show y = ((x+y)-(x-y))/2 by ring]
  exact E.div_mem (E.sub_mem hp hm) h2

lemma split_pair [IsAlgClosed K] (ha : IsAlgebraic E x) (hb : IsAlgebraic E y)
    (h : Swaps E x y) :
    PureTower E [0] (extend E (x-y)) ∧ x ∈ extend E (x-y) ∧ y ∈ extend E (x-y) := by
  have hp : x+y ∈ E := by
    apply fixed_over (ha.add hb)
    intro σ hσ
    rw [map_add]
    rcases h _ hσ with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [a,b,add_comm]
  have hm : (x-y)^2 ∈ E := by
    apply fixed_over ((ha.sub hb).pow _)
    intro σ hσ
    rw [map_pow,map_sub]
    rcases h _ hσ with ⟨a,b⟩|⟨a,b⟩
    · rw [a,b]
    rw [a,b]
    ring
  have he := step_extend E (x-y)
  refine ⟨.more (.radical 2 (by decide) ?_) (.empty _),midpoint (he.le hp) he.mem⟩
  rw [← zpow_natCast] at hm
  exact hm

open Equiv Equiv.Perm

variable {α : Type} [DecidableEq α] {v : α → K} {i j k : α}

lemma in_pair {g : Perm α} (h : ({i,j} : Finset α).map g.toEmbedding = {i,j}) :
    (g i = i ∧ g j = j) ∨ (g i = j ∧ g j = i) := by
  have hx (z : α) (hz : z ∈ ({i,j} : Finset α)) : g z = i ∨ g z = j := by
    have he : g z ∈ ({i,j} : Finset α) := h ▸ Finset.mem_map.mpr ⟨z,hz,rfl⟩
    simpa using he
  have ei := hx i (by simp)
  have ej := hx j (by simp)
  rcases ei with a|a <;> rcases ej with b|b
  · have he := g.injective (a.trans b.symm)
    exact Or.inl ⟨a,b.trans he⟩
  · exact Or.inl ⟨a,b⟩
  · exact Or.inr ⟨a,b⟩
  · have he := g.injective (a.trans b.symm)
    exact Or.inr ⟨a,b.trans he.symm⟩

lemma swaps_pair (h : symmetric v {i,j} E) : Swaps E (v i) (v j) := by
  intro σ hσ
  obtain ⟨g,hg,he⟩ := h _ hσ
  rw [hg,hg]
  rcases in_pair he with ⟨a,b⟩|⟨a,b⟩
  · exact Or.inl ⟨congrArg v a,congrArg v b⟩
  exact Or.inr ⟨congrArg v a,congrArg v b⟩

end Gross.LogTower
