import Gross.RootAction

/-! Adjoining a transcendental element preserves the permutation action. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {α : Type} {E : IntermediateField ℚ K}
    {w : K} {r : α → K}

def rel (E : IntermediateField ℚ K) : IntermediateField ℚ K :=
  (known ℚ (E : Set K)).toIntermediateField (fun a => known_mem ℚ (E.algebraMap_mem a))

lemma alg_rel (hw : Transcendental E w) : Transcendental (rel E) w := by
  intro h
  have hs : (rel E : Set K) ⊆ (known ℚ (E : Set K) : Set K) := Set.Subset.rfl
  exact hw (alg_field.mpr (trans_known hs (alg_field.mp h)))

def baseAut {σ : K ≃+* K} (h : Over E σ) : K ≃ₐ[E] K :=
  { σ with commutes' := fun x => h x.val x.property }

lemma transc_map {σ : K ≃+* K} (h : Over E σ) (hw : Transcendental E w) :
    Transcendental E (σ w) := by
  intro q
  apply hw
  obtain ⟨p,hp,he⟩ := q
  refine ⟨p,hp,(baseAut h).injective ?_⟩
  rw [map_zero,← Polynomial.aeval_algHom_apply]
  exact he

theorem regular_action [IsAlgClosed K] (hr : ∀ i, IsAlgebraic E (r i))
    (hw : Transcendental E w) : groupOf r E ≤ groupOf r (extend E w) := by
  rintro g ⟨σ,hσ,a⟩
  obtain ⟨τ,hτ,he⟩ :=
    conjugate_transcendentals (alg_rel (transc_map hσ hw)) (alg_rel hw)
  have ht : Over (rel E) τ := fun x hx => hτ ⟨x,hx⟩
  have t : Over E τ := fun _ hx => ht _ (known_mem ℚ hx)
  refine ⟨σ.trans τ,adjoin_action (comp_over t hσ) he,?_⟩
  intro i
  rw [RingEquiv.trans_apply,a]
  exact ht _ (alg_field.mp (hr _))

end Gross.LogTower
