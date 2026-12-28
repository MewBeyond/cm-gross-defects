import Gross.RootApplication
import Gross.RootConstruction
import Gross.Schedules

/-! Necessary and sufficient degree budgets for one, two or three new labels. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Fintype Permutation
variable {α : Type} {E : IntermediateField ℚ K} {L : K → K} {v : α → K}

/-- All the requested values are present after a tower whose positive
degrees fit the budget in order, with no limit on the zero entries. -/
def Obtain (L : K → K) (E : IntermediateField ℚ K) (v : α → K)
    (s : Finset α) (budget : List ℕ) : Prop :=
  ∃ F ds, Tower L E ds F ∧ Within ds budget ∧ ∀ i ∈ s, v i ∈ F

lemma prepare_unity {B : IntermediateField ℚ K} (hB : E ≤ B) (m : ℕ)
    (hu : m = 3 → HasUnity B) :
    ∃ D ds, PureTower E ds D ∧ D ≤ B ∧ (∀ d ∈ ds, d = 0) ∧ (m = 3 → HasUnity D) := by
  by_cases hm : m = 3
  · obtain ⟨w,hw,he⟩ := hu hm
    have h : w^3 ∈ E := by rw [cube_unity he];exact one_mem _
    rw [← zpow_natCast] at h
    exact ⟨extend E w,[0],.more (.radical 3 (by decide) h) (.empty _),
      extend_le hB hw,by simp,fun _ => ⟨w,(step_extend _ _).mem,he⟩⟩
  exact ⟨E,[],.empty _,hB,by simp,fun e => (hm e).elim⟩

/-- Sufficiency inside a prescribed subfield. Only a triple can need
a primitive cube root of unity. No transcendence input is used here. -/
theorem inside_field [IsAlgClosed K] [Fintype α] [DecidableEq α]
    {B : IntermediateField ℚ K} (hB : E ≤ B)
    (ha : ∀ i, IsAlgebraic E (v i)) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E) (hst : Stable E v)
    (s : Finset α) (hc : 8 ≤ card α) (hm : s.card ≤ 3)
    (hmem : ∀ i ∈ s, v i ∈ B) (hu : s.card = 3 → HasUnity B)
    {budget : List ℕ} (plan : Schedule (card α) s.card budget) :
    ∃ F ds, PureTower E ds F ∧ F ≤ B ∧ Within ds budget ∧ ∀ i ∈ s, v i ∈ F := by
  obtain ⟨D,free,t,hle,hf,hw⟩ := prepare_unity hB s.card hu
  obtain ⟨F,ds,u,hl,b,hv⟩ := build_schedule ha hi hg hst hc plan hm hw hle
    t.subset s ∅ (by simp) rfl hmem (by simp) (by simp)
  exact ⟨F,_,t.append u,hl,free_prefix hf b,hv⟩

theorem criterion [IsAlgClosed K] [Fintype α] [DecidableEq α]
    {p : ℕ} {val : K → ℚ} {ex : K → K}
    (hd : DiskLaws p val ex L) (ps : Numerical p val ex)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (ha : ∀ i, IsAlgebraic E (v i)) (hi : Function.Injective v)
    (hg : alternatingGroup α ≤ groupOf v E) (hst : Stable E v)
    (s : Finset α) (hc : 39 + s.card ≤ card α) (hn : card α ≤ 42)
    (budget : List ℕ) :
    Obtain L E v s budget ↔ Schedule (card α) s.card budget := by
  constructor
  · rintro ⟨F,ds,t,b,hv⟩
    exact b.transfer (by omega) (disk_schedule hd ps h he ha hi hg t hc hn s le_rfl hv)
  intro plan
  obtain ⟨F,ds,t,_,b,hv⟩ := build_schedule (B := ⊤) ha hi hg hst (by omega) plan
    (by omega) (fun _ => unity_exists h) le_top le_rfl s ∅ (by simp) rfl
    (fun _ _ => IntermediateField.mem_top) (by simp) (by simp)
  exact ⟨F,ds,t.allow L,b,hv⟩

end Gross.LogTower
