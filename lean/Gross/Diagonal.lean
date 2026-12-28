import Gross.LocalBasis
import Gross.CharacterSpace
import Gross.Localization

/-! The diagonal condition stated directly for tuples of continuous
characters. Its definition makes no reference to a logarithm, a matrix,
a rank bound or a finite list of generators. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue Module
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d)

abbrev Functions (p : ℕ) [Fact p.Prime] := Label → ℚ_[p] → ℚ_[p]

def diagonal : Submodule ℚ_[p] (Functions p) where
  carrier := {f | (∀ i, Local.Character (f i)) ∧
    ∀ x : FieldK, Away p x → ∑ i, f i (embedding h i x) = 0}
  zero_mem' := by
    refine ⟨fun _ => ⟨rfl,fun _ _ _ _ => (zero_add _).symm,fun _ _ => continuousAt_const⟩,?_⟩
    intro x _
    simp
  add_mem' := by
    rintro f g ⟨hf,af⟩ ⟨hg,ag⟩
    constructor
    · intro i
      refine ⟨?_,?_,fun x hx => ((hf i).cont x hx).add ((hg i).cont x hx)⟩
      · simp only [Pi.add_apply,(hf i).zero,(hg i).zero,add_zero]
      · intro x y hx hy
        simp only [Pi.add_apply,(hf i).add x y hx hy,(hg i).add x y hx hy]
        ring
    · intro x hx
      simp only [Pi.add_apply,Finset.sum_add_distrib,af x hx,ag x hx,add_zero]
  smul_mem' := by
    rintro a f ⟨hf,af⟩
    constructor
    · intro i
      refine ⟨?_,?_,fun x hx => continuousAt_const.mul ((hf i).cont x hx)⟩
      · simp only [Pi.smul_apply,smul_eq_mul,(hf i).zero,mul_zero]
      · intro x y hx hy
        simp only [Pi.smul_apply,smul_eq_mul,(hf i).add x y hx hy,mul_add]
    · intro x hx
      simp only [Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,af x hx,mul_zero]

def component (i : Label) : diagonal h →ₗ[ℚ_[p]] (ℚ_[p] → ℚ_[p]) :=
  (LinearMap.proj i).comp (diagonal h).subtype

variable (L : Normalized p)

lemma in_diagonal (c : Tuple Four ℚ_[p]) :
    (fun i => Local.pair L (c i)) ∈ diagonal h ↔ c ∈ space h L := by
  rw [all_p_units]
  change ((∀ i, Local.Character (Local.pair L (c i))) ∧ _) ↔ _
  rw [and_iff_right (fun i => Local.character L (c i))]
  apply forall_congr'
  intro x
  apply forall_congr'
  intro hx
  have he (i : Label) : Local.pair L (c i) (embedding h i x) =
      (valAt h x i : ℚ_[p])*(c i).2 - logAt h L x i*(c i).1 :=
    Local.apply_pair L _ ((map_ne_zero_iff _ (embedding h i).injective).mpr hx.nz)
  simp only [he,Finset.sum_sub_distrib,sub_eq_zero,evaluateOrder,Fintype.sum_prod_type,
    Fintype.sum_bool,logSum]
  exact eq_comm

def realizeLocal : space h L →ₗ[ℚ_[p]] diagonal h where
  toFun c := ⟨_,(in_diagonal h L c).mpr c.property⟩
  map_add' c u := by
    apply Subtype.ext
    funext i
    exact map_add (Local.pair L) (c.val i) (u.val i)
  map_smul' a c := by
    apply Subtype.ext
    funext i
    exact map_smul (Local.pair L) a (c.val i)

theorem realize_bijective : Function.Bijective (realizeLocal h L) := by
  constructor
  · intro u v e
    apply Subtype.ext
    funext i
    exact Local.pair_injective L (congrFun (congrArg Subtype.val e) i)
  · intro f
    have he (i : Label) : ∃! c, Local.pair L c = f.val i :=
      (Local.basis L _).mp (f.property.1 i)
    let c := fun i => (he i).choose
    have ht : (fun i => Local.pair L (c i)) = f.val := funext fun i => (he i).choose_spec.1
    have hc : c ∈ space h L := (in_diagonal h L c).mp (ht.symm ▸ f.property)
    exact ⟨⟨c,hc⟩,Subtype.ext ht⟩

def localEquiv : space h L ≃ₗ[ℚ_[p]] diagonal h :=
  LinearEquiv.ofBijective (realizeLocal h L) (realize_bijective h L)

end Gross.OcticField
