import Gross.FactorCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-! The cubic resolvent of a quartic, built from the three partitions
into two pairs. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential Factors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K] {E D B : IntermediateField ℚ K}

open Finset Equiv

def pairing (i j : Fin 4) : Fin 3 :=
  if i.val + j.val = 1 ∨ i.val + j.val = 5 then 0
  else if i.val + j.val = 2 ∨ i.val + j.val = 4 then 1 else 2

lemma pairing_cancel :
    ∀ i j k : Fin 4, i ≠ j → i ≠ k → pairing i j = pairing i k → j = k := by
  decide

def triplePerm (g : Perm (Fin 4)) : Perm (Fin 3) := by
  let f (i : Fin 3) := pairing (g 0) (g i.succ)
  have hi : Function.Injective f := by
    intro i j e
    have h := pairing_cancel (g 0) (g i.succ) (g j.succ)
      (fun h => Fin.succ_ne_zero _ (g.injective h.symm))
      (fun h => Fin.succ_ne_zero _ (g.injective h.symm)) e
    exact Fin.succ_injective _ (g.injective h)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)

def quarticRow (x : Fin 4 → K) (i : Fin 3) : K :=
  (∑ j, x j) - 2 * (x 0 + x i.succ)

def resolvent (x : Fin 4 → K) (i : Fin 3) : K := quarticRow x i ^ 2

variable {x : Fin 4 → K}

omit [CharZero K] in
lemma change_pair (i j : Fin 4) (h : i ≠ j) :
    ((∑ k, x k) - 2 * (x i + x j)) ^ 2 = resolvent x (pairing i j) := by
  fin_cases i <;> fin_cases j <;> first | (exact (h rfl).elim) |
    (simp [pairing,resolvent,quarticRow,Fin.sum_univ_succ] <;> ring)

lemma stable_triple (h : Stable E x) : Stable E (resolvent x) := by
  intro σ hσ
  obtain ⟨g,hg⟩ := h σ hσ
  refine ⟨triplePerm g,?_⟩
  have he : σ (∑ i, x i) = ∑ i, x i := by
    rw [map_sum]
    exact (sum_congr rfl fun i _ => hg i).trans (Equiv.sum_comp g x)
  intro i
  change σ (((∑ k, x k) - 2 * (x 0 + x i.succ)) ^ 2) =
    resolvent x (pairing (g 0) (g i.succ))
  rw [map_pow,map_sub,he,map_mul,map_ofNat,map_add,hg,hg]
  exact change_pair _ _ (fun e => Fin.succ_ne_zero _ (g.injective e.symm))

variable {α : Type} [Fintype α] {v : α → K}

lemma total_mem [IsAlgClosed K] (h : Stable E v) (ha : ∀ i, IsAlgebraic E (v i)) :
    (∑ i, v i) ∈ E := by
  apply fixed_over (sum_alg ha _)
  intro σ hσ
  obtain ⟨g,hg⟩ := h σ hσ
  rw [map_sum]
  exact (sum_congr rfl fun i _ => hg i).trans (Equiv.sum_comp g v)

lemma total_symm (h : Stable E v) : symmetric v univ E := by
  intro σ hσ
  obtain ⟨g,hg⟩ := h σ hσ
  refine ⟨g,hg,?_⟩
  ext i
  simp only [mem_map,mem_univ,true_and,Equiv.toEmbedding_apply,iff_true]
  exact g.surjective i

lemma alg_resolvent (ha : ∀ i, IsAlgebraic E (x i)) (i : Fin 3) :
    IsAlgebraic E (resolvent x i) := by
  have h2 : IsAlgebraic E (2 : K) := by
    rw [alg_field]
    exact ofNat_mem _ 2
  exact ((sum_alg ha univ).sub (h2.mul ((ha 0).add (ha i.succ)))).pow 2

theorem get_resolvent [IsAlgClosed K] (h : Stable E x)
    (ha : ∀ i, IsAlgebraic E (x i)) (hw : HasUnity E) :
    ∃ F ds, PureTower E ds F ∧ (∀ a ∈ ds, a = 0) ∧ ∀ i, quarticRow x i ^ 2 ∈ F := by
  have ht := stable_triple h
  have hr := alg_resolvent ha
  obtain ⟨F,ds,t,_,_,h0,hf⟩ := split_block (B := ⊤) le_top hr
    (show (univ : Finset (Fin 3)).card ≤ 3 by simp) (total_symm ht)
    (total_mem ht hr) (fun _ => hw) (fun _ _ => IntermediateField.mem_top)
  exact ⟨F,ds,t,h0,fun i => hf i (mem_univ _)⟩

end Gross.LogTower
