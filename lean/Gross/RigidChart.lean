import Gross.Parametric

/-! Recovery on a chart over the dual numbers. An infinitesimal motion with fixed data and slopes only moves the mark. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open TrivSqZeroExt Finset Matrix

variable {S Z J H K R : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H] [Field K]

def Pivots (M : Matrix R S K) (f : J → S) : Prop :=
  ∀ a : J → K, (∀ i, (∑ j, a j * M i (f j)) = 0) → ∀ j, a j = 0

omit [Fintype S] in
lemma Pivots.unique {M : Matrix R S K} {f : J → S} (hp : Pivots M f) (a : J → Jet K)
    (he : ∀ i, (∑ j, a j * inl (M i (f j)) : Jet K).snd = 0) :
    ∀ j, (a j).snd = 0 := by
  apply hp (fun j => (a j).snd)
  intro i
  have h := he i
  rw [snd_sum] at h
  refine (sum_congr rfl fun j _ => ?_).trans h
  change (a j).snd * M i (f j) = (a j).fst * 0 + (a j).snd * M i (f j)
  rw [mul_zero,zero_add]

namespace Index

variable (d : Index S J H) {x : d.Data Z → K} {y : d.Data Z → Jet K}

omit [Fintype Z] in
lemma constant_matrices
    (he : ∀ i, d.output y i = inl (d.output x i))
    (hd : ∀ i, d.slope y i = inl (d.slope x i)) :
    (∀ i s, d.vert y i s = inl (d.vert x i s)) ∧
      (∀ i s, d.horiz y i s = inl (d.horiz x i s)) := by
  have hv (i : S ⊕ Z) (s : S) : d.vert y i s = inl (d.vert x i s) := by
    have h := he (.inl (i,s))
    simp only [output,Sum.elim_inl] at h
    by_cases hi : i = .inl s
    · rw [if_pos hi,if_pos hi,hd,TrivSqZeroExt.inl_add] at h
      exact add_right_cancel h
    simpa [hi] using h
  refine ⟨hv,?_⟩
  rintro (i|z) s
  · exact hv (.inl s) i
  exact he (.inr (z,s))

omit [Fintype Z] in
lemma frozen
    (hc : Pivots (d.vert x) d.f) (hr : Pivots (d.horiz x) d.g)
    (he : ∀ i, d.output y i = inl (d.output x i))
    (hd : ∀ i, d.slope y i = inl (d.slope x i))
    (hm : ∀ j : d.Marks, (y (.inr (.inr (.inr j)))).snd = 0) :
    ∀ i, (y i).snd = 0 := by
  obtain ⟨hv,hh⟩ := d.constant_matrices he hd
  rintro (s|((⟨j,h⟩|⟨z,j⟩|⟨z,h⟩)|((⟨s,j⟩|⟨s,h⟩)|i)))
  · exact congrArg TrivSqZeroExt.snd (hd s)
  · change (d.core y j h).snd = 0
    rw [← get_core,hv]; rfl
  · change (d.bottom y z j).snd = 0
    rw [← get_bottom,hv]; rfl
  · change (d.right y z h).snd = 0
    rw [← get_right,hh]; rfl
  · have e := hc.unique (d.coef y s) (fun i => by
      simp_rw [← hv,d.vertical]
      rw [hv]
      rfl) j
    simpa only [coef,dif_pos s.2] using e
  · have e := hr.unique (d.dual y s) (fun i => by
      simp_rw [← hh,d.horizontal]
      rw [hh]
      rfl) h
    simpa only [dual,dif_pos s.2] using e
  exact hm i

omit [Fintype Z] in
lemma mark_zero
    (hx : ∀ s, d.vector y s = inl (d.vector x s)) :
    ∀ j : d.Marks, (y (.inr (.inr (.inr j)))).snd = 0 := by
  intro j
  have h := hx j
  rw [vector_extra _ _ _ (mem_erase.mp j.2).2,mark,dif_pos j.2] at h
  exact congrArg TrivSqZeroExt.snd h

end Index

end Gross.Spectrum
