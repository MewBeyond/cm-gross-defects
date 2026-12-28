import Gross.DiscLine

/-! Finite right inverses and coordinates for the marked line. -/

noncomputable section
namespace Gross.Disc

open Matrix
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000

def pinv : M14 F :=
  Matrix.of ![![1,0,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,1,0,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,1,0,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,1,0,0,0,0,0,0,0,0,0,0],
    ![0,0,0,0,1,0,0,0,0,0,0,0,0,0],
    ![55,127,38,103,160,149,97,87,44,122,46,205,56,57],
    ![116,165,106,222,221,76,148,1,12,88,128,196,57,113],
    ![0,0,0,0,0,1,0,0,0,0,0,0,0,0],
    ![200,36,218,146,16,219,181,231,165,101,175,227,69,137],
    ![120,117,194,79,89,77,189,187,49,119,12,132,97,22],
    ![144,158,9,144,50,137,42,12,29,172,67,224,32,45],
    ![83,194,42,229,201,146,5,179,179,121,179,189,194,12],
    ![0,0,0,0,0,0,0,0,0,0,0,0,1,0],
    ![0,0,0,0,0,0,0,0,0,0,0,0,0,1]]

theorem pencil_unit : IsUnit (pencil residue) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  apply Matrix.isUnit_det_of_right_inverse (B := pinv)
  apply cert14
  decide +kernel

lemma cert_columns (U : M14 F) (V W : Columns F)
    (h : ∀ i j, dot14 (U i) (fun k => V k j) = W i j) :
    U * V = W := by
  ext i j
  exact (dot14_eq _ _).trans (h i j)

lemma cert_parameter (x : D → F) (s : F)
    (h : ∀ i, dot14 (pencil residue i) x = rhs s i) :
    pencil residue *ᵥ x = rhs s := by
  funext i
  exact (dot14_eq _ _).trans (h i)

def first6 (U V : Columns F) : M6 F :=
  Matrix.of fun z => lead (U (silent z)) (V (silent z))

def last4 (U V : Columns F) : M64 F :=
  Matrix.of fun z => rest (U (silent z)) (V (silent z))

lemma completion {x : D → F} {f : Fin 5 → D} {B V : Columns F}
    {W : M14 F} {P : M6 F} {Q A : M64 F}
    (hw : augment f residue x = W) (hu : IsUnit W) (hb : W * B = lower F)
    (hv : residue * B = V) (hl : first6 B V = P) (ht : last4 B V = Q)
    (hp : IsUnit P) (ha : P * A = -Q) :
    Data f residue x B A := by
  have ep : front residue B = P := by rw [front,hv]; exact hl
  have eq : back residue B = Q := by rw [back,hv]; exact ht
  exact ⟨hw.symm ▸ hu,by rw [hw,hb],ep.symm ▸ hp,by rw [ep,eq,ha]⟩

end Gross.Disc
