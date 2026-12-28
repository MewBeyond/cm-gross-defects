import Gross.FactorResolvent

/-! Extracting all four remaining roots after the first root of a quintic. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential Factors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K] {E D B : IntermediateField ℚ K}

open Finset Equiv

lemma square_tower {α : Type} (x : α → K) (s : Finset α)
    (hs : ∀ i ∈ s, x i ^ 2 ∈ E) :
    ∃ F ds, PureTower E ds F ∧ (∀ a ∈ ds, a = 0) ∧ ∀ i ∈ s, x i ∈ F := by
  induction s using Finset.induction_on with
  | empty => exact ⟨E,[],.empty E,by simp,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨D,ds,t,hz,ht⟩ := ih (fun j h => hs j (mem_insert_of_mem h))
    have r := step_extend D (x i)
    have q : (x i)^ (2 : ℤ) ∈ D := by
      rw [show (2 : ℤ) = ↑(2 : ℕ) from rfl,zpow_natCast]
      exact t.subset (hs _ (mem_insert_self i s))
    have a : PureTower D [0] (extend D (x i)) :=
      .more (.radical 2 (by decide) q) (.empty _)
    refine ⟨_,_,t.append a,?_,?_⟩
    · intro b h
      rcases List.mem_append.mp h with e|e
      · exact hz b e
      simpa using e
    intro j hj
    rcases mem_insert.mp hj with rfl|e
    · exact r.mem
    exact r.le (ht j e)

lemma four_recover {x : Fin 4 → K}
    (h : (∑ i, x i) ∈ E) (hw : ∀ i, quarticRow x i ∈ E) :
    ∀ i, x i ∈ E := by
  have h2 : (2 : K) ∈ E := by simp
  have h4 : (4 : K) ∈ E := by simp
  have h0 : x 0 ∈ E := by
    have g : x 0 = ((∑ i, x i) - ∑ i, quarticRow x i) / 4 := by
      simp [quarticRow,Fin.sum_univ_succ]
      ring
    rw [g]
    exact E.div_mem (E.sub_mem h (E.sum_mem (fun i _ => hw i))) h4
  intro i
  refine Fin.cases h0 (fun j => ?_) i
  have g : x j.succ = ((∑ i, x i) - quarticRow x j)/2 - x 0 := by
    unfold quarticRow
    ring
  rw [g]
  exact E.sub_mem (E.div_mem (E.sub_mem h (hw j)) h2) h0

theorem free_four [IsAlgClosed K] {x : Fin 4 → K}
    (h : Stable E x) (ha : ∀ i, IsAlgebraic E (x i)) (hw : HasUnity E) :
    ∃ F ds, PureTower E ds F ∧ (∀ a ∈ ds, a = 0) ∧ ∀ i, x i ∈ F := by
  obtain ⟨D,ds,t,hz,hv⟩ := get_resolvent h ha hw
  obtain ⟨F,fs,u,h0,hf⟩ := square_tower (quarticRow x) univ (fun i _ => hv i)
  refine ⟨F,_,t.append u,?_,four_recover (u.subset (t.subset (total_mem h ha)))
    (fun i => hf i (mem_univ _))⟩
  intro a he
  exact (List.mem_append.mp he).elim (hz a) (h0 a)

variable {v : Fin 5 → K}

lemma stable_tail (h : Stable E v) (h0 : v 0 ∈ E) (hi : Function.Injective v) :
    Stable E (fun i : Fin 4 => v i.succ) := by
  intro σ hσ
  obtain ⟨g,hg⟩ := h σ hσ
  have e : g 0 = 0 := hi ((hg 0).symm.trans (hσ _ h0))
  have aux (i : Fin 4) : ∃ j : Fin 4, g i.succ = j.succ := by
    have hn : g i.succ ≠ 0 := fun p => Fin.succ_ne_zero _ (g.injective (p.trans e.symm))
    exact ⟨(g i.succ).pred hn,(Fin.succ_pred _ hn).symm⟩
  choose f hf using aux
  have p : Function.Injective f := by
    intro i j q
    exact Fin.succ_injective _ (g.injective ((hf i).trans
      ((congrArg Fin.succ q).trans (hf j).symm)))
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp p),?_⟩
  intro i
  exact (hg i.succ).trans (congrArg v (hf i))

theorem free_five [IsAlgClosed K] (h : Stable E v)
    (ha : ∀ i, IsAlgebraic E (v i)) (hw : HasUnity E)
    (h0 : v 0 ∈ E) (hi : Function.Injective v) :
    ∃ F ds, PureTower E ds F ∧ (∀ a ∈ ds, a = 0) ∧ ∀ i, v i ∈ F := by
  obtain ⟨F,ds,t,hz,hv⟩ := free_four (stable_tail h h0 hi) (fun i => ha i.succ) hw
  exact ⟨F,ds,t,hz,fun i => Fin.cases (t.subset h0) hv i⟩

end Gross.LogTower
