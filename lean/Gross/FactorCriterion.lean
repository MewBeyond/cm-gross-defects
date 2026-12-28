import Gross.FactorMix
import Gross.FactorSteps

/-! The exact criterion with one chosen root per independent factor. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential Factors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K] {E D B : IntermediateField ℚ K}

variable [IsAlgClosed K] {ι : Type} {z : ι → K} {d : ι → ℕ}
open Finset

theorem one_batch (ha : ∀ i, Limit E (z i) (d i))
    (s : Finset ι) (hb : ∀ i ∈ s, z i ∈ B) (he : E ≤ D) (hB : D ≤ B) :
    ∃ F a, PureTower D [a] F ∧ F ≤ B ∧ a ≤ ∏ i ∈ s, d i ∧ ∀ i ∈ s, z i ∈ F := by
  obtain ⟨x,hx,h,hs⟩ := primitive_batch ha s hb
  obtain ⟨t,ht,ht'⟩ := h.roots
  have h' : IsAlgebraic D x := alg_field.mpr (known_mono he (alg_field.mp h.alg))
  refine ⟨extend D x,_,.more (.poly (minpoly D x) (minpoly.ne_zero h'.isIntegral)
    (minpoly.aeval D x)) (.empty _),extend_le hB hx,?_,?_⟩
  · exact (orbit_degree h' t (fun σ hh => ht' σ fun _ m => hh _ (he m))).trans ht
  intro i hi
  have r := step_extend D x
  apply fixed_over (alg_field.mpr (known_mono (he.trans r.le) (alg_field.mp (ha i).alg)))
  intro σ hh
  exact hs σ (fun _ m => hh _ (r.le (he m))) (hh _ r.mem) i hi

theorem build_batches (ha : ∀ i, Limit E (z i) (d i))
    (he : E ≤ D) (hB : D ≤ B) {s : Finset ι} {ds : List ℕ}
    (p : Batches d s ds) (hb : ∀ i ∈ s, z i ∈ B) :
    ∃ F xs, PureTower D xs F ∧ F ≤ B ∧ Within xs ds ∧ ∀ i ∈ s, z i ∈ F := by
  induction p generalizing D with
  | empty ds =>
    have g : Within [] ds := by
      induction ds with
      | nil => exact .nil
      | cons _ _ ih => exact .skip ih
    exact ⟨D,[],.empty _,hB,g,by simp⟩
  | skip _ ih =>
    obtain ⟨F,xs,t,hl,b,hv⟩ := ih he hB hb
    exact ⟨F,xs,t,hl,.skip b,hv⟩
  | @pay s t a ds ht hp _ ih =>
    obtain ⟨L,c,k,hl,hc,hv⟩ := one_batch ha t (fun i h => hb i (ht h)) he hB
    obtain ⟨F,xs,u,hF,b,hz⟩ := ih (he.trans k.subset) hl (fun i h => hb i (sdiff_subset h))
    refine ⟨F,_,k.append u,hF,.pay (hc.trans hp) b,?_⟩
    intro i him
    by_cases hi : i ∈ t
    · exact u.subset (hv i hi)
    exact hz i (mem_sdiff.mpr ⟨him,hi⟩)

variable {α : Type} [Fintype α] {L : K → K} {v : α → K}
    {S : ι → Subgroup (Equiv.Perm α)} {j : ι → α}

/-- The inputs are algebraic labelled values, simple commuting factors
in their initial group, upper bounds on the individual target degrees,
and an action moving each target. -/
theorem batch_criterion {p : ℕ} {val : K → ℚ} {ex : K → K}
    (hd : DiskLaws p val ex L) (ps : Numerical p val ex)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (ha : ∀ i, IsAlgebraic E (v i)) (hi : Function.Injective v)
    (w : Family S d) (hg : ∀ i, S i ≤ groupOf v E)
    (hm : ∀ i, ∃ g ∈ S i, g (j i) ≠ j i)
    (hu : ∀ i, Limit E (v (j i)) (d i)) (s : Finset ι) (budget : List ℕ) :
    Obtain L E (v ∘ j) s budget ↔ Batches d s budget := by
  constructor
  · rintro ⟨F,ds,t,b,hv⟩
    apply Batches.transfer b (fun i => Nat.lt_of_lt_of_le (by decide : 0 < 2) (w.weights i).lower)
    have hc := to_chain (from_disk hd ps) (initial h he) ha t
    apply w.necessary hc s (fun i _ => hg i)
    intro i h' q
    obtain ⟨g,hy,ne⟩ := hm i
    exact ne (fixed_label hi (i := j i) (hv i h') g (q hy))
  intro plan
  obtain ⟨F,xs,t,_,b,hv⟩ := build_batches (z := v ∘ j) (B := ⊤) hu
    le_rfl le_top plan (fun _ _ => IntermediateField.mem_top)
  exact ⟨F,xs,t.allow L,b,hv⟩

end Gross.LogTower
