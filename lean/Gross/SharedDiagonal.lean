import Gross.Position
import Gross.FlagTable

/-! A single diagonal solves both compatibility conditions. -/

noncomputable section
namespace Gross.Bilateral.Shape

open Matrix
open scoped Classical
set_option autoImplicit false

variable (d : Shape) {A B F : Type} [Fintype A] [Fintype B] [Field F]

abbrev Domain (A B F : Type) := Matrix (d.All A B) (d.All A B) F
abbrev Adapted (A B F : Type) := Matrix (d.Std A B) (d.Std A B) F

def coords (M : d.Domain A B F) : d.Adapted A B F := d.dst.Y * M * d.src.X

lemma difference (M N : d.Domain A B F) :
    d.coords (M-N) = d.coords M - d.coords N := by
  rw [coords,Matrix.mul_sub,Matrix.sub_mul]
  rfl

def action (x : d.Cell A B → F) : d.Adapted A B F :=
  d.coords (diagonal (Fin d.z) x)

lemma entry (x : d.Cell A B → F) (i j : d.Std A B) :
    d.action x i j = ∑ s : d.Cell A B,
      d.dst.Y i (.inl s) * x s * d.src.X (.inl s) j := by
  rw [action,coords,diagonal,Matrix.mul_apply,Fintype.sum_sum_type]
  simp [Matrix.mul_diagonal]

lemma act_core (x : d.Cell A B → F) (i : Fin d.m) (j : Fin d.n) :
    d.action x (.inl (d.rowNum i)) (.inl (d.colNum j)) = d.diagonalImage x i j := by
  rw [entry]
  simp only [top_col,top_row,diagonalImage]

lemma act_strip (x : d.Cell A B → F) (z : Fin d.z) (i : d.Std A B) :
    d.action x (.inr z) i = 0 ∧ d.action x i (.inr z) = 0 := by
  rw [entry,entry]
  simp [dst,src,Completion.extendBy,extend]

lemma act_end (x : d.Cell A B → F) (u : A ⊕ B) :
    (∑ i : Fin d.k, d.action x (.inl (.inr u)) (d.vertical.index i)) = x (.inr u) := by
  have he (i : Fin d.k) :
      d.action x (.inl (.inr u)) (d.vertical.index i) =
        x (.inr u) * d.colBlock (.inr u) (d.kin i) := by
    change d.action x _ (.inl (d.colNum (d.kin i))) = _
    rw [entry]
    simp [extra_row,top_col,ite_mul]
  simp_rw [he]
  rw [← Finset.mul_sum,col_sum,mul_one]

section
omit [Fintype A] [Fintype B]

def colTarget (M : d.Adapted A B F) (i : Fin d.m) (j : Fin d.k) :=
  d.vertical.kernelForm (d.vertical.force M j) i

def rowTarget (M : d.Adapted A B F) (i : Fin d.t) (j : Fin d.n) :=
  d.horizontal.kernelForm (d.horizontal.force Mᵀ i) j

def endTarget (M : d.Adapted A B F) (b : B) :=
  ∑ j : Fin d.k, M (.inl (.inr (.inr b))) (d.vertical.index j)

def chooseD (M : d.Adapted A B F) : d.Cell A B → F :=
  d.assign (d.colTarget M) (fun i j => d.rowTarget M i (d.above j)) (d.endTarget M)

lemma agree (M : d.Adapted A B F) (i : Fin d.t) (j : Fin d.k) :
    d.rowTarget M i (d.kin j) = d.colTarget M (d.tin i) j := by
  have hi : (d.tin i).val < d.r := i.2.trans_le (le_max_right _ _)
  have hj : (d.kin j).val < d.r := j.2.trans_le (le_max_left _ _)
  rw [rowTarget,colTarget,Window.kernelForm,Window.kernelForm,dif_pos hj,dif_pos hi]
  rfl

end

variable (M : d.Adapted A B F)

lemma column_compatibility : d.vertical.compatible (M - d.action (d.chooseD M)) := by
  intro j i
  have he : d.action (d.chooseD M) (.inl (d.vertical.atIndex i)) (d.vertical.index j) =
      d.colTarget M i j :=
    (d.act_core _ i (d.kin j)).trans (d.first _ _ _ i j)
  simp only [Window.kernelForm,Window.force,Matrix.sub_apply,he,
    (d.act_strip _ _ _).1,sub_zero]
  rw [colTarget,Window.kernelForm]
  unfold Window.force
  abel

lemma row_compatibility : d.horizontal.compatible (M - d.action (d.chooseD M))ᵀ := by
  intro i j
  have he : d.action (d.chooseD M) (d.horizontal.index i) (.inl (d.horizontal.atIndex j)) =
      d.rowTarget M i j := by
    apply (d.act_core (d.chooseD M) (d.tin i) j).trans
    rcases d.partition j with ⟨k,rfl⟩|⟨k,rfl⟩
    · exact (d.first _ _ _ _ _).trans (d.agree M i k).symm
    · exact d.second _ _ _ _ _
  simp only [Window.kernelForm,Window.force,Matrix.transpose_apply,Matrix.sub_apply,he,
    (d.act_strip _ _ _).2,sub_zero]
  rw [rowTarget,Window.kernelForm]
  simp only [Window.force,Matrix.transpose_apply]
  abel

lemma end_compatibility (b : B) :
    d.endTarget (M - d.action (d.chooseD M)) b = 0 := by
  rw [endTarget]
  simp only [Matrix.sub_apply,Finset.sum_sub_distrib]
  rw [act_end]
  exact sub_self _

end Gross.Bilateral.Shape
