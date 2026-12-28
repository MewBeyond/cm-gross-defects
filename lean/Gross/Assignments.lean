import Gross.Links

/-! How to partition the selected coordinates according to three integer degrees. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Finset Filter
open scoped Topology

variable {X Y S T K F : Type} [Fintype X] [Fintype Y] [Fintype S] [Fintype T]
    [NontriviallyNormedField K] [CompleteSpace K] [Field F] [Algebra F K] [Countable F]
    {p : S} {f : (X → K) → Y → K} {a b : (X → K) → S → K} {x : X → K}

omit [Countable F] in
theorem assign_using (t : Tangent p f a b x T)
    (hd : Dense (known F (∅ : Set K) : Set K))
    {r h u c : ℕ} (hc : Fintype.card X = Fintype.card Y + (r+(h+u+c)))
    {P : (d : Links p) → (↥d.C → K) → Prop}
    (hP : ∀ d : Links p, #d.C = c → Links.fills (P d))
    (hv : Fintype.card T ≤ h+u+c) (hs : r+h ≤ Fintype.card S)
    {V : Set (X → K)} (hV : V ∈ 𝓝 x) :
    ∃ (d : Links p) (y : X → K), y ∈ V ∧ f y = f x ∧
      d.constrained F (a y) (b y) ∧ P d (d.extra (b y)) ∧
      #d.A = r ∧ #d.B = h+u+c ∧ #d.H = h ∧ #d.C = c := by
  obtain ⟨A,B,hA,hB,hp,hi⟩ := t.select r (h+u+c) hc hv
  obtain ⟨H,hH,hH'⟩ := Finset.exists_subset_card_eq (show h ≤ #B by omega)
  obtain ⟨C,hC,hC'⟩ := Finset.exists_subset_card_eq
    (show c ≤ #(B \ H) by rw [card_sdiff_of_subset hH]; omega)
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card ↥H ≤ Fintype.card ↥(univ \ A) by
      rw [Fintype.card_coe,Fintype.card_coe,card_sdiff_of_subset (subset_univ _),card_univ]
      omega)
  let d : Links p := ⟨A,B,H,C,fun i => (j i).val,Subtype.val_injective.comp j.injective,
    fun i => (mem_sdiff.mp (j i).2).2,hH,fun _ h => (mem_sdiff.mp (hC h)).1,
    fun _ h => (mem_sdiff.mp (hC h)).2,hp⟩
  have he : Fintype.card X = Fintype.card Y + (#d.A + #d.B) := by
    change _ = _ + (#A + #B)
    rw [hA,hB,hc]
  obtain ⟨y,hy,heq,ha,he'⟩ := d.prescribe t (hP d hC') hd he hi hV
  exact ⟨d,y,hy,heq,ha,he',hA,hB,hH',hC'⟩

theorem assign (t : Tangent p f a b x T)
    (hf : AlgebraicIndependent F (f x)) (hd : Dense (known F (∅ : Set K) : Set K))
    {r h u c : ℕ} (hc : Fintype.card X = Fintype.card Y + (r+(h+u+c)))
    (hv : Fintype.card T ≤ h+u+c) (hs : r+h ≤ Fintype.card S)
    {V : Set (X → K)} (hV : V ∈ 𝓝 x) :
    ∃ (d : Links p) (y : X → K), y ∈ V ∧ f y = f x ∧
      d.constrained F (a y) (b y) ∧ AlgebraicIndependent F (Sum.elim (f x) (d.extra (b y))) ∧
      #d.A = r ∧ #d.B = h+u+c ∧ #d.H = h ∧ #d.C = c := by
  exact assign_using t hd hc (P := fun _ w => AlgebraicIndependent F (Sum.elim (f x) w))
    (fun d _ => extend_near hf (↥d.C)) hv hs hV


/-- Four nonnegative multiplicities specify the affine constraints. -/
theorem allocation {s k q α β γ : ℕ}
    (hk : 1 ≤ k) (hu : k ≤ q) (ha : q ≤ α) (ha' : α ≤ s)
    (_hb : q-k ≤ β) (hb' : β < s)
    (hg : s+(q-k) ≤ γ) (hg' : γ ≤ α+β) :
    ∃ r h u c : ℕ, q+(r+(h+u+c)) = s+(k-1) ∧ k-1 ≤ h+u+c ∧ r+h ≤ s ∧
      r+α = s ∧ β+1+u = s ∧ γ+h = α+β ∧ γ = s+(q-k)+c := by
  exact ⟨s-α,α+β-γ,s-1-β,γ-(s+(q-k)),by omega,by omega,by omega,by omega,by omega,
    by omega,by omega⟩

end Gross.Spectrum
