import Gross.Axes
import Gross.Canonical
import Gross.BasisTransport
import Gross.Blend

/-! The head rows and columns, and the effect of the two changes
of basis at the designated coordinates. -/

noncomputable section
namespace Gross.Bilateral.Shape

open Matrix
open scoped Classical
set_option autoImplicit false

variable (d : Shape) {A B F : Type} [Field F]

def vertical : Window d.q d.z d.r :=
  ⟨d.k,d.m_le,le_max_left _ _,max_le (Nat.le_add_right _ _) d.tk⟩
def horizontal : Window d.q d.z d.r :=
  ⟨d.t,d.n_le,le_max_right _ _,max_le d.kt (Nat.le_add_right _ _)⟩

abbrev All (A B : Type) := d.Cell A B ⊕ Fin d.z
abbrev Std (A B : Type) := d.Axis A B ⊕ Fin d.z

variable [Fintype A] [Fintype B]

def src : Completion (d.Std A B) (d.All A B) F := d.xFrame.extendBy _
def dst : Completion (d.Std A B) (d.All A B) F := d.yFrame.dual.extendBy _

def model : Base (d.All A B) (Fin d.k) (Fin d.t) F :=
  (d.vertical.base d.horizontal).turn d.src d.dst

lemma top_col (s : d.Cell A B) (j : Fin d.n) :
    d.src.X (.inl s) (.inl (d.colNum j)) = (d.colBlock s j : F) :=
  Completion.col d.colNum d.colOrder d.colBlock s j

lemma top_row (s : d.Cell A B) (i : Fin d.m) :
    d.dst.Y (.inl (d.rowNum i)) (.inl s) = (d.rowBlock s i : F) :=
  Completion.col d.rowNum d.rowOrder d.rowBlock s i

lemma extra_row (u : A ⊕ B) (s : d.Cell A B) :
    d.dst.Y (.inl (.inr u)) (.inl s) = (if s = .inr u then (1:F) else 0) := by
  have hn : (.inr u : d.Axis A B) ∉ Set.range d.rowNum := by
    rintro ⟨x,h⟩
    cases h
  change Completion.columns d.rowNum d.rowOrder (d.rowBlock (F := F)) s (.inr u) = _
  rw [Completion.columns,of_apply,dif_neg hn]
  by_cases e : s = .inr u <;> simp [rowOrder,e]

lemma src_at_pivot (i : Fin d.k) (j : d.Axis A B) :
    d.xFrame.X (d.pivot i) j = (if d.low i = j then (1:F) else 0) := by
  have he : ((d.xFrame (A := A) (B := B) (F := F)).Y * (d.xFrame (A := A) (B := B) (F := F)).X) (d.low i) j = (if d.low i = j then (1:F) else 0) := by
    rw [Completion.yx]
    by_cases e : d.low i = j <;> simp [Matrix.one_apply,e]
  have h (s : d.Cell A B) :
      d.xFrame.Y (d.low i) s = (if d.pivot i = s then (1:F) else 0) := by
    exact (Completion.row d.colNum d.colOrder d.colBlock d.colDual (d.kin i) s).trans
      (d.col_dual_k i s)
  rw [Matrix.mul_apply] at he
  simpa [h,ite_mul] using he

lemma src_extra (u : A ⊕ B) (j : d.Axis A B) :
    d.xFrame.X (.inr u) j =
      (if .inr u = j then (1:F) else 0) + (if d.low d.firstK = j then 1 else 0) := by
  by_cases h : j ∈ Set.range d.colNum
  · obtain ⟨i,rfl⟩ := h
    change (d.src (F := F)).X (.inl (.inr u)) (.inl (d.colNum i)) = _
    rw [top_col]
    have hn : (.inr u : d.Axis A B) ≠ d.colNum i := by intro h; cases h
    simp [hn,low,colBlock]
  · have hn : d.low d.firstK ≠ j := fun e => h ⟨_,e⟩
    change Completion.columns d.colNum d.colOrder (d.colBlock (F := F)) (.inr u) j = _
    rw [Completion.columns,of_apply,dif_neg h,if_neg hn,add_zero]
    cases j <;> simp [colOrder]

def markPos : (Fin d.k ⊕ B) ↪ d.Cell A B :=
  ⟨Sum.elim d.pivot (fun b => .inr (.inr b)),by
    rintro (i|b) (j|c) he
    · exact congrArg Sum.inl (d.pivot_inj he)
    · cases he
    · cases he
    · exact congrArg Sum.inr (Sum.inr.inj (Sum.inr.inj he))⟩

def layout : Layout (d.Cell A B) (Fin d.z) (Fin d.k) (Fin d.t) A B F where
  b := d.model
  dpos := Function.Embedding.inl.trans Function.Embedding.inr
  vpos := d.markPos
  hr z i := by
    change ((d.src (A := A) (B := B) (F := F)).X *
      Window.pick (F := F) (d.vertical.index (E := A ⊕ B))) (.inr z) i = 0
    rw [Window.pick_right]
    rfl
  hl z i := by
    change ((Window.pick (F := F) (d.horizontal.index (E := A ⊕ B)))ᵀ *
      (d.dst (A := A) (B := B) (F := F)).Y) i (.inr z) = 0
    rw [Window.pick_left]
    rfl
  initial s := by
    have hh (i : Fin d.k) : d.model.U (.inl s) i = (d.colBlock s (d.kin i) : F) :=
      (Window.pick_right (d.src (F := F)).X d.vertical.index (.inl s) i).trans (d.top_col s (d.kin i))
    unfold mark
    simp_rw [hh]
    exact d.col_sum s

end Gross.Bilateral.Shape
