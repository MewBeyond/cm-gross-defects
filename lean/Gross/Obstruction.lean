import Gross.Margin
import Mathlib.Tactic.Positivity
import Gross.Plucker

/-! Every three-space gives a nonzero vector of minors. The stability
test forces these minors to vanish on an entire real box. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false

abbrev Multiplier := Pos × Pos × List ℤ
abbrev Data := Pos → List ℤ

def linearTerm (M : Data) (l : Multiplier) : Term 84 :=
  let (i,j,t) := l
  ((List.finRange 9).map (fun k =>
    let a := signed i j k
    (a.1,entry (M i) k * a.2)),t)

def errorTerm (l : Multiplier) : Term 84 :=
  let (i,j,t) := l
  ((List.finRange 9).map (fun k =>
    let a := signed i j k
    (a.1,|a.2|)),t.map abs)

def near (M : Data) (A : Pos → Pos → ℝ) :=
  ∀ i k, i ≠ k → 20000*|(entry (M i) k : ℝ)-A i k| ≤ 1

def equations (A : Pos → Pos → ℝ) (x : Slot → ℝ) :=
  ∀ i j, ∑ k, A i k * atom (signed i j k) x = 0

def magn (x : Slot → ℝ) (i : Slot) := |x i|

lemma get_abs (v : List ℤ) (k : ℕ) :
    (v.map abs).getD k 0 = |v.getD k 0| := by
  induction v generalizing k with
  | nil => simp [List.getD]
  | cons a v ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

lemma eval_abs (v : List ℤ) (x : Slot → ℝ) :
    |eval v x| ≤ eval (v.map abs) (magn x) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simp only [eval,entry,get_abs,Int.cast_abs,abs_mul,magn]
  exact le_rfl

lemma linear_value (M : Data) (i j : Pos) (t : List ℤ) (x : Slot → ℝ) :
    value (linearTerm M (i,j,t)).1 x =
      ∑ k, (entry (M i) k : ℝ) * atom (signed i j k) x := by
  simp only [linearTerm,value,List.map_map,← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro k _
  simp [atom,mul_assoc]

lemma error_value (i j : Pos) (t : List ℤ) (x : Slot → ℝ) :
    value (errorTerm (i,j,t)).1 (magn x) =
      ∑ k, |atom (signed i j k) x| := by
  simp only [errorTerm,value,List.map_map,← Fin.sum_univ_def]
  apply Finset.sum_congr rfl
  intro k _
  simp [atom,abs_mul,magn]

variable {M : Data} {A : Pos → Pos → ℝ} {x : Slot → ℝ}

lemma bound_linear (ha : near M A) (hx : equations A x) (i j : Pos) (t : List ℤ) :
    20000*|value (linearTerm M (i,j,t)).1 x| ≤
      value (errorTerm (i,j,t)).1 (magn x) := by
  rw [linear_value,error_value,← sub_zero (∑ k, (entry (M i) k : ℝ) *
    atom (signed i j k) x),← hx i j,← Finset.sum_sub_distrib]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num : (0:ℝ) ≤ 20000)).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [← sub_mul,abs_mul,← mul_assoc]
  by_cases h : i = k
  · subst k
    rcases lt_trichotomy i j with hl|rfl|hl
    · simp [signed,hl,not_lt_of_ge hl.le,atom]
    · simp [signed,atom]
    · simp [signed,hl,not_lt_of_ge hl.le,atom]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha i k h)

lemma bound_term (ha : near M A) (hx : equations A x) (l : Multiplier) :
    20000*term (linearTerm M l) x ≤ term (errorTerm l) (magn x) := by
  obtain ⟨i,j,t⟩ := l
  refine (mul_le_mul_of_nonneg_left (le_abs_self _) (by norm_num : (0:ℝ) ≤ 20000)).trans ?_
  rw [term,abs_mul,← mul_assoc,term]
  exact mul_le_mul (bound_linear ha hx i j t) (eval_abs t x) (abs_nonneg _)
    (le_trans (by positivity) (bound_linear ha hx i j t))

lemma linear_sum (ha : near M A) (hx : equations A x) (ls : List Multiplier) :
    20000*form (ls.map (linearTerm M)) x ≤ form (ls.map errorTerm) (magn x) := by
  induction ls with
  | nil => simp [form_sum]
  | cons l ls ih =>
    simp only [form_sum,List.map_cons,List.sum_cons,mul_add] at ih ⊢
    exact add_le_add (bound_term ha hx l) ih

def terms (M : Data) (ps : List Relation) (s : List Square) (ls : List Multiplier) :
    List (Term 84) :=
  ps.flatMap relation ++ s.map squareTerm ++ ls.map (linearTerm M)

def validates (M : Data) (ps : List Relation) (s : List Square) (ls : List Multiplier) :=
  ∀ i, dominant (fun j => rows j (terms M ps s ls))
    (fun j => rows j (ls.map errorTerm)) i = true

theorem obstruction {ps : List Relation} {s : List Square} {ls : List Multiplier}
    (hv : validates M ps s ls) (ha : near M A) (X : Frame) (hx : equations A (minors X)) :
    minors X = 0 := by
  by_contra hn
  have hc := margin _ _ hv (minors X) hn
  change form (ls.map errorTerm) (magn (minors X)) <
    20000*form (terms M ps s ls) (minors X) at hc
  rw [terms,form_append,form_append,zero_relations] at hc
  linarith [nonpos s (minors X),linear_sum ha hx ls]

end Gross.RealNine
