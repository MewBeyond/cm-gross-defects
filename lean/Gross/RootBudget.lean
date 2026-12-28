import Gross.RootTower

/-! Transferring a necessary schedule to a larger budget. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Permutation

/-- Actual operations are read against the available polynomial degrees.
An unused bound may be skipped and every zero-cost operation is free. -/
inductive Within : List ℕ → List ℕ → Prop where
  | nil : Within [] []
  | skip {xs ys d} : Within xs ys → Within xs (d :: ys)
  | free {xs ys} : Within xs ys → Within (0 :: xs) ys
  | pay {xs ys b d} : b ≤ d → Within xs ys → Within (b :: xs) (d :: ys)

lemma leading {n m d : ℕ} {ds : List ℕ} (h : Schedule n m (d :: ds)) :
    Schedule n m ds ∨ ∃ b, 0 < b ∧ b ≤ m ∧ n.choose b ≤ d ∧ Schedule (n-b) (m-b) ds := by
  cases h with
  | zero => exact Or.inl (.zero _ _)
  | skip h => exact Or.inl h
  | take hb h' hd hs => exact Or.inr ⟨_,hb,h',hd,hs⟩

theorem Within.transfer {xs ys : List ℕ} (b : Within xs ys)
    {n m : ℕ} (hn : m ≤ n) (hs : Schedule n m xs) : Schedule n m ys := by
  induction b generalizing n m with
  | nil => exact hs
  | skip _ ih => exact Schedule.skip (ih hn hs)
  | free _ ih =>
    rcases leading hs with h|⟨a,_,ha,hc,_⟩
    · exact ih hn h
    exact ((Nat.choose_pos (ha.trans hn)).not_ge hc).elim
  | pay hd _ ih =>
    rcases leading hs with h|⟨a,hp,ha,hc,h⟩
    · exact Schedule.skip (ih hn h)
    exact Schedule.take hp ha (hc.trans hd) (ih (by omega) h)

lemma free_prefix {ds xs ys : List ℕ} (h : ∀ d ∈ ds, d = 0) (b : Within xs ys) :
    Within (ds ++ xs) ys := by
  induction ds with
  | nil => exact b
  | cons d ds ih =>
    have hd : d = 0 := h d List.mem_cons_self
    subst d
    exact .free (ih (fun e he => h e (List.mem_cons_of_mem _ he)))

variable {E D F : IntermediateField ℚ K} {xs ys : List ℕ}

/-- Restriction used for the constructive implication. -/
inductive PureOperation (E : IntermediateField ℚ K) (w : K) : ℕ → Prop where
  | poly (p : Polynomial E) (hp : p ≠ 0) (hw : Polynomial.aeval w p = 0) :
      PureOperation E w p.natDegree
  | radical (n : ℤ) (hn : n ≠ 0) (hw : w^n ∈ E) : PureOperation E w 0

inductive PureTower :
    IntermediateField ℚ K → List ℕ → IntermediateField ℚ K → Prop where
  | empty (E) : PureTower E [] E
  | more {E w d ds D} : PureOperation E w d → PureTower (extend E w) ds D →
      PureTower E (d :: ds) D

theorem PureTower.allow (t : PureTower E xs D) (L : K → K) : Tower L E xs D := by
  induction t with
  | empty => exact .empty _
  | more op _ ih =>
    cases op with
    | poly p hp hw => exact .more (.poly p hp hw) ih
    | radical n hn hw => exact .more (.radical n hn hw) ih

theorem PureTower.subset (t : PureTower E xs D) : E ≤ D := by
  induction t with
  | empty => exact le_rfl
  | more _ _ ih => exact (step_extend _ _).le.trans ih

theorem PureTower.append (t : PureTower E xs D) (u : PureTower D ys F) : PureTower E (xs ++ ys) F := by
  induction t with
  | empty => exact u
  | more op _ ih => exact .more op (ih u)

end Gross.LogTower
