import Gross.FormRows
import Mathlib.Tactic.LinearCombination

/-! Signed three-row minors and the quadratic identities they satisfy. -/

noncomputable section
namespace Gross.RealNine

set_option autoImplicit false

abbrev Pos := Fin 9
abbrev Slot := Fin 84
abbrev Row := ℝ × ℝ × ℝ
abbrev Frame := Pos → Row

def det (a b c : Row) : ℝ :=
  a.1*(b.2.1*c.2.2-b.2.2*c.2.1) -
  a.2.1*(b.1*c.2.2-b.2.2*c.1) +
  a.2.2*(b.1*c.2.1-b.2.1*c.1)

def addr (i j k : Pos) : Slot :=
  ⟨(84 - (9-i.val)*(8-i.val)*(7-i.val)/6 + (8-i.val)*(7-i.val)/2 -
     (9-j.val)*(8-j.val)/2 + k.val - j.val - 1) % 84, Nat.mod_lt _ (by decide)⟩

def signed (i j k : Pos) : Atom 84 :=
  if i < j then
    if j < k then (addr i j k,1)
    else if i < k ∧ k < j then (addr i k j,-1)
    else if k < i then (addr k i j,1)
    else (0,0)
  else if j < i then
    if i < k then (addr j i k,-1)
    else if j < k ∧ k < i then (addr j k i,1)
    else if k < j then (addr k j i,-1)
    else (0,0)
  else (0,0)

def triples : List (Pos × Pos × Pos) :=
  (List.finRange 9).flatMap fun i =>
    (List.finRange 9).flatMap fun j =>
      ((List.finRange 9).filter fun k => decide (i < j ∧ j < k)).map fun k => (i,j,k)

def decode (s : Slot) : Pos × Pos × Pos := triples.getD s.val (0,0,0)

set_option maxHeartbeats 4000000 in
lemma ordered : ∀ i j k : Pos, i < j → j < k → decode (addr i j k) = (i,j,k) := by
  decide +kernel

def minors (X : Frame) (s : Slot) :=
  det (X (decode s).1) (X (decode s).2.1) (X (decode s).2.2)

lemma ends {i j k : Pos} (h₁ : ¬ j < k) (h₂ : ¬ (i < k ∧ k < j)) (h₃ : ¬ k < i) :
    i = k ∨ k = j := by
  by_cases l : i < k
  · exact Or.inr (le_antisymm (le_of_not_gt h₁) (le_of_not_gt (fun t => h₂ ⟨l,t⟩)))
  exact Or.inl (le_antisymm (le_of_not_gt h₃) (le_of_not_gt l))

lemma act (X : Frame) (i j k : Pos) :
    atom (signed i j k) (minors X) = det (X i) (X j) (X k) := by
  have h (a b c : Pos) (hab : a < b) (hbc : b < c) :
      minors X (addr a b c) = det (X a) (X b) (X c) := by
    simp [minors,ordered a b c hab hbc]
  unfold signed
  split
  next hij =>
    split
    next hjk => simp [atom,h i j k hij hjk]
    next nhjk =>
      split
      next hmid => simp [atom,h i k j hmid.1 hmid.2,det]; ring
      next nmid =>
        split
        next hki => simp [atom,h k i j hki hij,det]; ring
        next nhki =>
          rcases (ends nhjk nmid nhki) with rfl|rfl <;> simp [atom,det] <;> ring
  next nhij =>
    split
    next hji =>
      split
      next hik => simp [atom,h j i k hji hik,det]; ring
      next nhik =>
        split
        next hmid => simp [atom,h j k i hmid.1 hmid.2,det]; ring
        next nmid =>
          split
          next hkj => simp [atom,h k j i hkj hji,det]; ring
          next nhkj =>
            rcases (ends nhik nmid nhkj) with rfl|rfl <;> simp [atom,det] <;> ring
    next nhji =>
      have : i = j := le_antisymm (le_of_not_gt nhji) (le_of_not_gt nhij)
      subst j
      simp [atom,det]
      ring

abbrev Relation := Pos × Pos × Pos × Pos × Pos × Pos × ℤ

def product (c : ℤ) (a b : Atom 84) : Term 84 :=
  ([a],single b.1.val (c*b.2))

def relation (p : Relation) : List (Term 84) :=
  let (i,j,a,b,c,d,h) := p
  [product h (signed i j a) (signed b c d),
   product (-h) (signed i j b) (signed a c d),
   product h (signed i j c) (signed a b d),
   product (-h) (signed i j d) (signed a b c)]

lemma term_product (c : ℤ) (a b : Atom 84) (x : Slot → ℝ) :
    term (product c a b) x = (c : ℝ)*atom a x*atom b x := by
  simp [term,product,value,eval_single,atom]
  ring

set_option maxHeartbeats 2000000 in
theorem plucker (u v a b c d : Row) :
    det u v a * det b c d - det u v b * det a c d +
    det u v c * det a b d - det u v d * det a b c = 0 := by
  unfold det
  ring

lemma zero_relation (p : Relation) (X : Frame) :
    form (relation p) (minors X) = 0 := by
  obtain ⟨i,j,a,b,c,d,h⟩ := p
  simp only [relation,form_sum,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,term_product,act,Int.cast_neg]
  linear_combination (h:ℝ) * plucker (X i) (X j) (X a) (X b) (X c) (X d)

lemma zero_relations (ps : List Relation) (X : Frame) :
    form (ps.flatMap relation) (minors X) = 0 := by
  induction ps with
  | nil => simp [form_sum]
  | cons a ps ih =>
    rw [List.flatMap_cons,form_append,zero_relation,ih,add_zero]

abbrev Square := List (Atom 84) × ℕ

def squareTerm (s : Square) : Term 84 := (s.1,dense (-(s.2:ℤ)) s.1)

lemma nonpos (s : List Square) (x : Slot → ℝ) :
    form (s.map squareTerm) x ≤ 0 := by
  induction s with
  | nil => simp [form_sum]
  | cons a s ih =>
    rw [show (a::s).map squareTerm = [squareTerm a]++s.map squareTerm from rfl, form_append]
    apply add_nonpos _ ih
    simp only [form_sum,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      term,squareTerm,eval_dense,Int.cast_neg,Int.cast_natCast]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) a.2) (sq_nonneg (value a.1 x))]

end Gross.RealNine
