import Gross.FactorFive

/-! The exact ordered cost, even when all five roots of each selected
polynomial are requested. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential Factors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K] {E D B : IntermediateField ℚ K}

open Finset
variable {ι : Type} {v : ι × Fin 5 → K} {L : K → K}

lemma Within.free_end {xs ys zs : List ℕ} (h : Within xs ys)
    (z : ∀ a ∈ zs, a = 0) : Within (xs ++ zs) ys := by
  induction h with
  | nil =>
    rw [List.nil_append]
    simpa only [List.append_nil] using free_prefix z .nil
  | skip _ ih => exact .skip ih
  | free _ ih => exact .free ih
  | pay he _ ih => exact .pay he ih

variable [IsAlgClosed K]

lemma complete_fives (ha : ∀ a, IsAlgebraic E (v a)) (hi : Function.Injective v)
    (hc : ClosedBlocks E v) (hw : HasUnity E) (h : E ≤ D)
    (s : Finset ι) (h0 : ∀ i ∈ s, v (i,0) ∈ D) :
    ∃ F ds, PureTower D ds F ∧ (∀ a ∈ ds, a = 0) ∧ ∀ i ∈ s, ∀ y, v (i,y) ∈ F := by
  induction s using Finset.induction_on with
  | empty => exact ⟨D,[],.empty D,by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨A,ds,t,hz,hv⟩ := ih (fun j e => h0 j (mem_insert_of_mem e))
    have q := h.trans t.subset
    have hi' : Function.Injective (fun y : Fin 5 => v (i,y)) :=
      fun _ _ e => congrArg Prod.snd (hi e)
    obtain ⟨F,fs,u,hf,hy⟩ := free_five ((hc i).extend q)
      (fun y => raise_roots ha q (i,y)) (hw.up q) (t.subset (h0 i (mem_insert_self i s))) hi'
    refine ⟨F,_,t.append u,?_,?_⟩
    · intro a e
      exact (List.mem_append.mp e).elim (hz a) (hf a)
    intro j hj y
    rcases mem_insert.mp hj with rfl|e
    · exact hy y
    exact u.subset (hv j e y)

def ObtainAll (L : K → K) (E : IntermediateField ℚ K) (v : ι × Fin 5 → K)
    (s : Finset ι) (budget : List ℕ) : Prop :=
  ∃ F ds, Tower L E ds F ∧ Within ds budget ∧ ∀ i ∈ s, ∀ y, v (i,y) ∈ F

theorem split_every_five (h : Constants L E) (ha : ∀ a, IsAlgebraic E (v a))
    (hi : Function.Injective v) (hc : ClosedBlocks E v)
    (s : Finset ι) (budget : List ℕ) (hu : s.card ≤ room 5 budget) :
    ObtainAll L E v s budget := by
  have p := (uniform s budget (by decide : 1 < 5)).mpr hu
  obtain ⟨D,ds,t,_,b,h0⟩ := build_batches (z := fun i => v (i,0)) (B := ⊤)
    (five_limits hc ha (fun _ => 0)) le_rfl le_top p (fun _ _ => IntermediateField.mem_top)
  obtain ⟨F,fs,u,hf,hv⟩ := complete_fives ha hi hc (unity_exists h) t.subset s h0
  exact ⟨F,_,(t.append u).allow L,b.free_end hf,hv⟩

open Polynomial

/-- The splitting-field input consists only of the isolated alternating
actions over the initial field on the labelled roots. -/
theorem quintic_criterion [Fintype ι]
    {p : ℕ} {val : K → ℚ} {ex : K → K}
    (hd : DiskLaws p val ex L) (ps : Numerical p val ex)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (P : ι → Polynomial E) (hp : ∀ i, (P i).natDegree = 5)
    (hi : Function.Injective v)
    (roots : ∀ i x, aeval x (P i) = 0 ↔ x ∈ Set.range (fun y => v (i,y)))
    (hg : ∀ i, (block i).range ≤ groupOf v E)
    (s : Finset ι) (budget : List ℕ) :
    ObtainAll L E v s budget ↔ s.card ≤ room 5 budget := by
  have hs (i : ι) := stable_roots (P i)
    (show P i ≠ 0 by intro e; have q := hp i; rw [e,natDegree_zero] at q; omega)
    (show Function.Injective (fun y : Fin 5 => v (i,y)) from
      fun _ _ e => congrArg Prod.snd (hi e)) (roots i)
  have ha : ∀ a, IsAlgebraic E (v a) := fun a => (hs a.1).1 a.2
  have hc : ClosedBlocks E v := fun i => (hs i).2
  constructor
  · rintro ⟨F,ds,t,b,hv⟩
    exact (five_choices hd ps h he ha hi hc hg (fun _ => 0) s budget).mp
      ⟨F,ds,t,b,fun i e => hv i e 0⟩
  exact split_every_five h ha hi hc s budget

end Gross.LogTower
