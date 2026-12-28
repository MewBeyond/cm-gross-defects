import Gross.LocalRoots
import Gross.OcticField

/-! The eight maps from the explicitly constructed number field.
There are no further embeddings into either local field. -/

noncomputable section
namespace Gross.OcticField

open PadicInt Polynomial OcticData Residue Function
set_option autoImplicit false

def α : FieldK := AdjoinRoot.root rational

lemma aeval_octic {E : Type} [Field E] [Algebra ℚ E] (x : E) :
    aeval x rational = Residue.octic x := by
  simp [rational,g,Residue.octic,map_ofNat]

theorem equation : Residue.octic α = 0 := by
  rw [← aeval_octic,α,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

theorem no_real (σ : FieldK →ₐ[ℚ] ℝ) : False := by
  have he := congrArg σ equation
  simp only [Residue.octic,map_add,map_mul,map_pow,map_ofNat,map_zero] at he
  exact (ne_of_gt (by positivity)) he

abbrev Label := Four × Bool

def reduced (p : ℕ) (d : Table) (j : Label) : ZMod p :=
  if j.2 then (gen d j.1).root else -((gen d j.1).root : ZMod p)

def Separate (p : ℕ) (d : Table) : Prop :=
  ∀ i j : Label, reduced p d i = reduced p d j → i = j

theorem separate509 : Separate 509 at509 := by unfold Separate; decide +kernel
theorem separate1619 : Separate 1619 at1619 := by unfold Separate; decide +kernel

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d)

def localRoot (j : Label) : ℤ_[p] :=
  if j.2 then points h j.1 else -points h j.1

lemma reduction (j : Label) : toZMod (localRoot h j) = reduced p d j := by
  unfold localRoot reduced
  split
  · exact (points_spec h _).2
  · rw [map_neg,(points_spec h _).2]

lemma local_eq (j : Label) : aeval (localRoot h j : ℚ_[p]) rational = 0 := by
  rw [aeval_octic]
  have he : Residue.octic (localRoot h j) = 0 := by
    unfold localRoot
    split
    · exact (points_spec h _).1
    · have hm := (points_spec h j.1).1
      unfold Residue.octic at *
      linear_combination hm
  have hm := congrArg ((↑) : ℤ_[p] → ℚ_[p]) he
  unfold Residue.octic at *
  push_cast at hm
  exact hm

def embedding (j : Label) : FieldK →ₐ[ℚ] ℚ_[p] :=
  AdjoinRoot.liftHom rational _ (local_eq h j)

@[simp] lemma image_root (j : Label) : embedding h j α = (localRoot h j : ℚ_[p]) :=
  AdjoinRoot.liftHom_root _ _

theorem all_maps (s : Separate p d) : Bijective (embedding h) := by
  haveI : FiniteDimensional ℚ FieldK := .of_finrank_pos (by rw [degree_eight]; decide)
  have hi : Injective (embedding h) := by
    intro i j he
    have hm := congrArg (fun σ : FieldK →ₐ[ℚ] ℚ_[p] => σ α) he
    change embedding h i α = embedding h j α at hm
    rw [image_root,image_root] at hm
    have hr : localRoot h i = localRoot h j := Subtype.ext hm
    apply s
    rw [← reduction h,← reduction h,hr]
  apply hi.bijective_of_nat_card_le
  apply (card_algHom_le_finrank ℚ FieldK ℚ_[p]).trans
  rw [degree_eight,Nat.card_eq_fintype_card]
  decide

local instance small : Fact (Nat.Prime 509) := ⟨prime509⟩
local instance large : Fact (Nat.Prime 1619) := ⟨prime1619⟩

theorem maps509 : Bijective (embedding checked509) := all_maps _ separate509
theorem maps1619 : Bijective (embedding checked1619) := all_maps _ separate1619

end Gross.OcticField
