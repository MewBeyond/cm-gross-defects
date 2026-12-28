import Gross.Adjustment

/-! Specialization of the polynomial matrix identities. -/

noncomputable section
namespace Gross
namespace Grid

open Matrix Finset
open scoped Classical
set_option autoImplicit false

variable {I Z A B R L : Type} [CommRing R] [CommRing L]
variable (o : I) (D : Data I Z A B R) (f : R →+* L)

@[simp] lemma unit_map :
    (unitRows o : BasisRows I Z A B R).map f = unitRows o := by
  ext
  simp [unitRows,apply_ite f]

@[simp] lemma select_map :
    (select : Matrix I (Col I Z A B) R).map f = select := by
  ext
  simp [select,apply_ite f]

lemma insert_map (v : Row I Z A B → R) (s : Col I Z A B) :
    f (insertRow o v s) = insertRow o (f ∘ v) s := by
  rcases s with ⟨j,i⟩|e
  · cases j <;> simp [insertRow,apply_ite f]
  · rfl

variable [Fintype I] [Fintype Z] [Fintype A] [Fintype B]

@[simp] lemma unit_mul_map (r : Row I Z A B) (i : I) :
    f ((D * (unitRows o : BasisRows I Z A B R)) r i) = (D.map f * (unitRows o : BasisRows I Z A B L)) r i := by
  change ((D * (unitRows o : BasisRows I Z A B R)).map f) r i = _
  rw [Matrix.map_mul,unit_map]

@[simp] lemma slopes_map (s : Col I Z A B) :
    f (slopes o D s) = slopes o (D.map f) s := by
  rcases s with ⟨j,i⟩|(a|b) <;> simp [slopes,map_sum]

@[simp] lemma tangent_map : (tangent o D).map f = tangent o (D.map f) := by
  ext
  simp [tangent,diagUp,apply_ite f]

@[simp] lemma correction_map : (correction o D).map f = correction o (D.map f) := by
  ext s i
  simp [correction,insert_map,Function.comp_def]

lemma add_map {X Y : Type} (M N : Matrix X Y R) :
    (M+N).map f = M.map f + N.map f := by
  ext
  simp

lemma neg_map {X Y : Type} (M : Matrix X Y R) :
    (-M).map f = -M.map f := by
  ext
  simp

@[simp] lemma basis_map : (basisChange o D).map f = basisChange o (D.map f) := by
  rw [basisChange,add_map,correction_map,unit_map]
  rfl

@[simp] lemma marked_map (s : Col I Z A B) : f (marked o D s) = marked o (D.map f) s := by
  unfold marked
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => congrArg (fun M : BasisRows I Z A B L => M s i)
    (basis_map o D f)

@[simp] lemma transform_map : (transform o D).map f = transform o (D.map f) := by
  have h : (base o : Data I Z A B R).map f = base o := by
    ext r c
    exact map_base o f r c
  simp [transform,tail,add_map,neg_map,h]

@[simp] lemma marked_zero (s : Col I Z A B) : marked o (0 : Data I Z A B R) s = 1 := by
  have hd : slopes o (0 : Data I Z A B R) = 0 := by
    funext t
    rcases t with ⟨j,i⟩|(a|b) <;> simp [slopes]
  have ht : tangent o (0 : Data I Z A B R) = 0 := by
    ext
    simp [tangent,diagUp,hd]
  have hc : correction o (0 : Data I Z A B R) = 0 := by
    ext t h
    rcases t with ⟨j,i⟩|e
    · cases j <;> simp [correction,insertRow,ht]
    · simp [correction,insertRow,ht]
  rw [marked,basisChange,hc,add_zero,unit_sum]

end Grid
end Gross
