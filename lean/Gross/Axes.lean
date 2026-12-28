import Gross.Shape

/-! The two coordinate systems on the common square. -/

noncomputable section
namespace Gross.Bilateral.Shape

open Matrix Function
open scoped Classical
set_option autoImplicit false

variable (d : Shape) {A B F : Type} [Field F]

def rowBlock : Matrix (d.Cell A B) (Fin d.m) F :=
  Matrix.of fun c i => match c with
  | .inl (.inl (j,_)) => if j = i then 1 else 0
  | .inl (.inr (j,_)) => if d.tin j = i then 1 else 0
  | .inr _ => 0

def colBlock : Matrix (d.Cell A B) (Fin d.n) F :=
  Matrix.of fun c i => match c with
  | .inl (.inl (_,j)) => if d.kin j = i then 1 else 0
  | .inl (.inr (_,j)) => (if d.kin d.firstK = i then 1 else 0) +
      (if d.above j = i then 1 else 0)
  | .inr _ => if d.kin d.firstK = i then 1 else 0

def rowDual : Matrix (Fin d.m) (d.Cell A B) F :=
  Matrix.of fun i s => if .inl (d.rowLabel i) = s then 1 else 0

def colDual : Matrix (Fin d.n) (d.Cell A B) F :=
  Matrix.of fun i s => (if .inl (d.label i) = s then 1 else 0) -
    (if i.val < d.k then 0 else if .inl (d.label (d.kin d.firstK)) = s then 1 else 0)

def pivot (i : Fin d.k) : d.Cell A B := .inl (d.label (d.kin i))

@[simp] lemma col_dual_k (i : Fin d.k) (s : d.Cell A B) :
    d.colDual (d.kin i) s = (if d.pivot i = s then (1:F) else 0) := by
  simp [colDual,pivot,show (d.kin i).val < d.k from i.2]

lemma pivot_inj : Injective (d.pivot : Fin d.k → d.Cell A B) :=
  fun _ _ e => d.kin_inj (d.label_inj (Sum.inl.inj e))

lemma col_sum (c : d.Cell A B) : (∑ i, d.colBlock c (d.kin i)) = (1:F) := by
  have e (l : Fin d.ell) (i : Fin d.k) : d.above l ≠ d.kin i := Ne.symm (d.distinct _ _)
  rcases c with (⟨j,i⟩|⟨j,i⟩)|a <;> simp [colBlock,e,d.kin_inj.eq_iff]

variable [Fintype A] [Fintype B]

lemma row_inv :
    d.rowDual (A := A) (B := B) * d.rowBlock = (1 : Matrix (Fin d.m) (Fin d.m) F) := by
  ext i j
  simp [Matrix.mul_apply,rowDual,ite_mul,rowLabel,rowBlock,Matrix.one_apply]

lemma col_inv :
    d.colDual (A := A) (B := B) * d.colBlock = (1 : Matrix (Fin d.n) (Fin d.n) F) := by
  ext i j
  rcases d.partition i with ⟨x,rfl⟩|⟨x,rfl⟩
  · simp [Matrix.mul_apply,ite_mul,colBlock,pivot,Matrix.one_apply]
  · have he : ¬ (d.above x).val < d.k := by simp [above]
    simp only [Matrix.mul_apply,colDual,of_apply,if_neg he,sub_mul,Finset.sum_sub_distrib]
    simp [ite_mul,colBlock,Matrix.one_apply]

def arrangement {a : ℕ} (h : a ≤ d.q) (p : Fin a ↪ d.Box) :
    {e : Fin d.q ≃ d.Box // ∀ i, e (cut h i) = p i} :=
  let f := (Fintype.equivFinOfCardEq d.card_box).symm
  ⟨(align f (cut h) p).choose,(align f (cut h) p).choose_spec⟩

def colOrder : d.Axis A B ≃ d.Cell A B :=
  Equiv.sumCongr (d.arrangement d.n_le ⟨d.label,d.label_inj⟩).val (Equiv.refl _)
def rowOrder : d.Axis A B ≃ d.Cell A B :=
  Equiv.sumCongr (d.arrangement d.m_le ⟨d.rowLabel,d.row_inj⟩).val (Equiv.refl _)

omit [Fintype A] [Fintype B] in
@[simp] lemma col_order (i : Fin d.n) :
    d.colOrder (d.colNum i) = (.inl (d.label i) : d.Cell A B) :=
  congrArg Sum.inl ((d.arrangement d.n_le ⟨d.label,d.label_inj⟩).property i)

omit [Fintype A] [Fintype B] in
@[simp] lemma row_order (i : Fin d.m) :
    d.rowOrder (d.rowNum i) = (.inl (d.rowLabel i) : d.Cell A B) :=
  congrArg Sum.inl ((d.arrangement d.m_le ⟨d.rowLabel,d.row_inj⟩).property i)

omit [Fintype A] [Fintype B] in
lemma row_other (x : d.Axis A B) (h : x ∉ Set.range d.rowNum) (i : Fin d.m) :
    d.rowDual i (d.rowOrder x) = (0:F) := by
  have hn : .inl (d.rowLabel i) ≠ d.rowOrder x :=
    fun e => h ⟨i,d.rowOrder.injective ((d.row_order _).trans e)⟩
  simp [rowDual,hn]

omit [Fintype A] [Fintype B] in
lemma col_other (x : d.Axis A B) (h : x ∉ Set.range d.colNum) (i : Fin d.n) :
    d.colDual i (d.colOrder x) = (0:F) := by
  have hn (j : Fin d.n) : .inl (d.label j) ≠ d.colOrder x :=
    fun e => h ⟨j,d.colOrder.injective ((d.col_order _).trans e)⟩
  simp only [colDual,of_apply,if_neg (hn i),if_neg (hn _),ite_self,sub_self]

def xFrame : Completion (d.Axis A B) (d.Cell A B) F :=
  Completion.finish d.colNum d.colOrder d.colBlock d.colDual (by rw [d.col_inv]; ext; simp [Matrix.one_apply]) d.col_other

def yFrame : Completion (d.Axis A B) (d.Cell A B) F :=
  Completion.finish d.rowNum d.rowOrder d.rowBlock d.rowDual (by rw [d.row_inv]; ext; simp [Matrix.one_apply]) d.row_other

end Gross.Bilateral.Shape
