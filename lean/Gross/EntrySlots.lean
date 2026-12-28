import Gross.Assignments
import Gross.EntryCost

/-! Use any prescribed entries in the free coordinates, with room for
an independent list in the remaining coordinates. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter

namespace Entries

variable {Y P C K F : Type} [Fintype Y] [Fintype C] [Field F]

def labels [Field K] (F : Type) [Field F] [Algebra F K]
    (y : Y → K) (p : P → K) (M : Finset P) (w : C → K) : Prop :=
  ∃ (T : Type) (inst : Fintype T), letI := inst; ∃ t : T → K,
    #M + Fintype.card T = Fintype.card C ∧
    AlgebraicIndependent F (Sum.elim y t) ∧
    (∀ W : Subfield K, (∀ i, w i ∈ W) → ∀ i, t i ∈ W) ∧
    ∀ W : Subfield K, known F ∅ ≤ W → (∀ i, w i ∈ W) → ∀ i ∈ M, p i ∈ W

theorem populate [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K]
    [Countable F] {y : Y → K} {p : P → K} {M : Finset P}
    (hi : AlgebraicIndependent F y) (hd : Dense (known F (∅ : Set K) : Set K))
    (hm : #M ≤ Fintype.card C) :
    Links.fills (labels (C := C) F y p M) := by
  intro U ho hn
  let T := Fin (Fintype.card C - #M)
  have hc : #M + Fintype.card T = Fintype.card C := by
    rw [Fintype.card_fin,Nat.add_sub_of_le hm]
  let e := Fintype.equivOfCardEq (show Fintype.card (↥M ⊕ T) = Fintype.card C by
    rw [Fintype.card_sum,Fintype.card_coe,hc])
  obtain ⟨v,hv,hv'⟩ := extend_near hi T (fun i => U (e (.inr i)))
    (fun _ => ho _) (fun _ => hn _)
  have pick (i : ↥M) : ∃ a ∈ known F (∅ : Set K), a + p i ∈ U (e (.inl i)) := by
    apply hd.exists_mem_open ((ho (e (.inl i))).preimage (continuous_id.add continuous_const))
    obtain ⟨z,hz⟩ := hn (e (.inl i))
    exact ⟨z - p i,by simpa using hz⟩
  choose a ha he using pick
  let b := Sum.elim (fun i : ↥M => a i + p i) v
  let w := b ∘ e.symm
  have hw (i) : w (e i) = b i := by simp [w]
  refine ⟨w,?_,T,inferInstance,v,hc,hv',?_,?_⟩
  · intro j
    obtain ⟨i,rfl⟩ := e.surjective j
    rw [hw]
    cases i with
    | inl i => exact he i
    | inr i => exact hv i
  · intro W h i
    have h' := h (e (.inr i))
    rw [hw] at h'
    exact h'
  · intro W h₀ h i hi
    have h' := h (e (.inl ⟨i,hi⟩))
    rw [hw] at h'
    simpa [b] using W.sub_mem h' (h₀ (ha ⟨i,hi⟩))

end Entries
end Gross.Spectrum
