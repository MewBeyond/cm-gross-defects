import Gross.DiscData

/-! Two square completions. The first records the last two coordinates
on the line. The second gives a basis on the complement of its marked point. -/

noncomputable section
namespace Gross.Disc

open Matrix
set_option autoImplicit false
set_option maxHeartbeats 1500000

abbrev Columns (K : Type) := Matrix D (Fin 5) K
def silent : Fin 6 → D := ![0,1,2,3,4,7]
def live : Fin 8 → D := ![5,6,8,9,10,11,12,13]

theorem partition : ∀ i : D, (∃ z, i = silent z) ∨ (∃ s, i = live s) := by
  decide +kernel

variable {K T : Type} [CommRing K] [CommRing T]

def row {n : ℕ} (i : Fin n) : Fin n → K := Pi.single i 1

def pencil (R : M14 K) : M14 K :=
  Matrix.of ![row 0,row 1,row 2,row 3,row 4,row 7,R 0,R 1,R 2,R 3,R 4,R 7,row 12,row 13]

def rhs (t : K) : D → K := ![0,0,0,0,0,0,0,0,0,0,0,0,t,1]

def active (R : M14 K) (x : D → K) (i : D) : D → K :=
  x i • R i - (R *ᵥ x) i • row i

def augment (f : Fin 5 → D) (R : M14 K) (x : D → K) : M14 K :=
  let r := active R x
  Matrix.of ![r 5,r 6,r 8,r 9,r 10,r 11,r 12,r 13,row 13,
    row (f 0),row (f 1),row (f 2),row (f 3),row (f 4)]

def lower (K : Type) [CommRing K] : Columns K :=
  Matrix.of ![0,0,0,0,0,0,0,0,0,row 0,row 1,row 2,row 3,row 4]

def extra (K : Type) [CommRing K] : D → K := Pi.single 8 1

lemma row_dot {n : ℕ} (i : Fin n) (v : Fin n → K) : row i ⬝ᵥ v = v i := by
  simp [row]

lemma active_dot (R : M14 K) (x v : D → K) (i : D) :
    active R x i ⬝ᵥ v = x i * (R *ᵥ v) i - (R *ᵥ x) i * v i := by
  rw [active,sub_dotProduct,smul_dotProduct,smul_dotProduct,row_dot]
  rfl

lemma map_row {n : ℕ} (φ : K →+* T) (i j : Fin n) : φ (row i j) = row i j := by
  by_cases he : i = j
  · subst j
    simp [row]
  simp [row,Ne.symm he]

lemma map_pencil (φ : K →+* T) (R : M14 K) :
    φ.mapMatrix (pencil R) = pencil (φ.mapMatrix R) := by
  ext i j
  fin_cases i <;> simp [pencil,map_row,RingHom.mapMatrix_apply]

lemma map_rhs (φ : K →+* T) (t : K) : φ ∘ rhs t = rhs (φ t) := by
  funext i
  fin_cases i <;> simp [rhs]

lemma map_active (φ : K →+* T) (R : M14 K) (x : D → K) (i j : D) :
    φ (active R x i j) = active (φ.mapMatrix R) (φ ∘ x) i j := by
  have e : φ ((R *ᵥ x) i) = (φ.mapMatrix R *ᵥ (φ ∘ x)) i := φ.map_mulVec R x i
  simp [active,e,map_row,RingHom.mapMatrix_apply]

lemma map_augment (φ : K →+* T) (f : Fin 5 → D) (R : M14 K) (x : D → K) :
    φ.mapMatrix (augment f R x) = augment f (φ.mapMatrix R) (φ ∘ x) := by
  ext i j
  fin_cases i <;> simp [augment,map_active,map_row,RingHom.mapMatrix_apply]

lemma map_lower (φ : K →+* T) : (lower K).map φ = lower T := by
  ext i j
  fin_cases i <;> simp [lower,map_row]

lemma marked (R : M14 K) (x : D → K) (t : K) (h : pencil R *ᵥ x = rhs t) :
    (∀ z, x (silent z) = 0 ∧ (R *ᵥ x) (silent z) = 0) ∧ x 12 = t ∧ x 13 = 1 := by
  have h0 (i) := congrFun h i
  simp only [mulVec,pencil,of_apply,rhs] at h0
  constructor
  · intro z
    fin_cases z
    · exact ⟨(row_dot _ x).symm.trans (h0 0),h0 6⟩
    · exact ⟨(row_dot _ x).symm.trans (h0 1),h0 7⟩
    · exact ⟨(row_dot _ x).symm.trans (h0 2),h0 8⟩
    · exact ⟨(row_dot _ x).symm.trans (h0 3),h0 9⟩
    · exact ⟨(row_dot _ x).symm.trans (h0 4),h0 10⟩
    · exact ⟨(row_dot _ x).symm.trans (h0 5),h0 11⟩
  exact ⟨(row_dot _ x).symm.trans (h0 12),(row_dot _ x).symm.trans (h0 13)⟩

end Gross.Disc
