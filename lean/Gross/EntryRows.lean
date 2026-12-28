import Gross.EntrySolve
import Gross.Correspondence

/-! The smaller horizontal matrix has the same column relations. Two
selected minors can be held fixed throughout an open neighborhood. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter
open scoped Topology

namespace Index
open Entries CrossBlock

variable {S Z J H K : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H]
    (d : Index S J H)

section
variable [Field K] (x : d.Data Z → K)

def left : Matrix (S ⊕ Z) J K := (d.vert x).submatrix id d.f
def rightPart : Matrix (J ⊕ Z) H K := (slice (d.horiz x) d.f).submatrix id d.g

omit [Fintype Z] in
lemma enough (h : Pivots (d.horiz x) d.g) (a : H → K)
    (ha : ∀ i, (∑ j, a j * d.rightPart x i j) = 0) : ∀ j, a j = 0 := by
  apply h a
  rintro (s|z)
  · change (∑ j, a j * d.vert x (.inl (d.g j)) s) = 0
    simp_rw [← d.vertical x s,Finset.mul_sum]
    rw [sum_comm]
    apply sum_eq_zero
    intro i _
    have eq : (∑ j, a j * d.vert x (.inl (d.g j)) (d.f i)) = 0 := ha (.inl i)
    simp_rw [mul_left_comm (a _ : K)]
    rw [← Finset.mul_sum,eq,mul_zero]
  · exact ha (.inr z)

end

variable [NontriviallyNormedField K] {x : d.Data Z → K}

lemma cont_vert (i : S ⊕ Z) (s : S) :
    Continuous (fun y : d.Data Z → K => d.vert y i s) := by
  apply continuous_iff_continuousAt.mpr
  intro y
  obtain ⟨_,h,_⟩ := (d.t_vert i s (K := K)).2 y
  exact h.continuousAt

lemma cont_right (i : J ⊕ Z) (h : H) :
    Continuous (fun y : d.Data Z → K => d.rightPart y i h) := by
  cases i with
  | inl i => exact d.cont_vert (.inl (d.g h)) (d.f i)
  | inr z =>
    change Continuous (fun y : d.Data Z → K => d.horiz y (.inr z) (d.g h))
    simp_rw [d.get_right]
    exact continuous_apply _

theorem windows (hc : Pivots (d.vert x) d.f) (hr : Pivots (d.horiz x) d.g) :
    ∃ (u : J → S ⊕ Z) (r : H → J ⊕ Z),
      ∀ᶠ y in 𝓝 x, IsUnit (square (d.left y) u) ∧ IsUnit (square (d.rightPart y) r) := by
  obtain ⟨u,hu⟩ := Entries.pick (M := d.left x) hc
  obtain ⟨r,hr⟩ := Entries.pick (d.enough x hr)
  exact ⟨u,r,(persists (M := d.left) (fun i j => d.cont_vert i (d.f j)) hu).and
    (persists (M := d.rightPart) d.cont_right hr)⟩

end Index
end Gross.Spectrum
