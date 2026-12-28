import Gross.RootBasis
import Gross.RootOrder

/-! The group of permutations of algebraic labels realized over an intermediate field. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {α : Type} {E D : IntermediateField ℚ K}
    {w : K} {r : α → K}

def Over (E : IntermediateField ℚ K) (σ : K ≃+* K) : Prop :=
  ∀ x ∈ E, σ x = x

def Acts (r : α → K) (σ : K ≃+* K) (g : Equiv.Perm α) : Prop :=
  ∀ i, σ (r i) = r (g i)

lemma comp_over {σ τ : K ≃+* K} (h : Over E σ) (k : Over E τ) :
    Over E (τ.trans σ) := by
  intro x hx
  rw [RingEquiv.trans_apply,k _ hx,h _ hx]

lemma inv_over {σ : K ≃+* K} (h : Over E σ) : Over E σ.symm := by
  intro x hx
  exact σ.injective ((σ.apply_symm_apply _).trans (h _ hx).symm)

omit [CharZero K] in
lemma comp_acts {σ τ : K ≃+* K} {g h : Equiv.Perm α}
    (a : Acts r σ g) (b : Acts r τ h) :
    Acts r (τ.trans σ) (g*h) := by
  intro x
  rw [RingEquiv.trans_apply,b,a,Equiv.Perm.mul_apply]

omit [CharZero K] in
lemma inv_acts {σ : K ≃+* K} {g : Equiv.Perm α} (a : Acts r σ g) :
    Acts r σ.symm g⁻¹ := by
  intro x
  apply σ.injective
  rw [σ.apply_symm_apply,a,Equiv.Perm.apply_inv_self]

def groupOf (r : α → K) (E : IntermediateField ℚ K) : Subgroup (Equiv.Perm α) where
  carrier := {g | ∃ σ : K ≃+* K, Over E σ ∧ Acts r σ g}
  one_mem' := ⟨RingEquiv.refl _,fun _ _ => rfl,fun _ => rfl⟩
  mul_mem' := by
    rintro _ _ ⟨σ,hσ,a⟩ ⟨τ,hτ,b⟩
    exact ⟨τ.trans σ,comp_over hσ hτ,comp_acts a b⟩
  inv_mem' := by
    rintro _ ⟨σ,hσ,a⟩
    exact ⟨σ.symm,inv_over hσ,inv_acts a⟩

theorem fixed_label (hi : Function.Injective r) {i : α} (hr : r i ∈ E) :
    Permutation.Fixed (groupOf r E) i := by
  rintro g ⟨σ,hσ,a⟩
  exact hi ((a i).symm.trans (hσ _ hr))

lemma adjoin_action {σ : K ≃+* K} (h : Over E σ) (e : σ w = w) :
    Over (IntermediateField.adjoin ℚ (insert w (E : Set K))) σ := by
  let T : IntermediateField ℚ K := {
    carrier := {x | σ x = x}
    add_mem' := by rintro x y (hx : σ x = x) (hy : σ y = y); exact (map_add _ _ _).trans (by rw [hx,hy])
    zero_mem' := map_zero _
    mul_mem' := by rintro x y (hx : σ x = x) (hy : σ y = y); exact (map_mul _ _ _).trans (by rw [hx,hy])
    one_mem' := map_one _
    algebraMap_mem' := by intro a; exact σ.toRingHom.map_rat_algebraMap a
    inv_mem' := by rintro x (hx : σ x = x); exact (map_inv₀ _ _).trans (by rw [hx])
  }
  have hs : insert w (E : Set K) ⊆ (T : Set K) := Set.insert_subset e (fun _ hx => h _ hx)
  exact fun _ hx => IntermediateField.adjoin_le_iff.mpr hs hx

def extend (E : IntermediateField ℚ K) (w : K) :=
  IntermediateField.adjoin ℚ (insert w (E : Set K))

lemma extend_le (h : E ≤ D) (hw : w ∈ D) : extend E w ≤ D :=
  IntermediateField.adjoin_le_iff.mpr (Set.insert_subset hw (fun _ hx => h hx))

theorem step_extend (E : IntermediateField ℚ K) (w : K) :
    Step E (extend E w) w := by
  have hs := IntermediateField.subset_adjoin ℚ (insert w (E : Set K))
  refine ⟨fun _ hx => hs (Set.mem_insert_of_mem _ hx),hs (Set.mem_insert _ _),?_⟩
  intro x hx
  let T := known ℚ (insert w (E : Set K))
  let B : IntermediateField ℚ K := T.toIntermediateField
    (fun a => known_mem ℚ (Set.mem_insert_of_mem _ (E.algebraMap_mem a)))
  have he : insert w (E : Set K) ⊆ (B : Set K) := fun _ hz => known_mem ℚ hz
  exact IntermediateField.adjoin_le_iff.mpr he hx

end Gross.LogTower
