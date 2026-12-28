import Gross.Perturb

/-! A full local image in coordinates that include arbitrary matched linear links. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Finset Filter
open scoped Topology

variable {X Y S T K : Type} [Fintype X] [Fintype Y] [Fintype S]
  [NontriviallyNormedField K]
  {p : S} {f : (X → K) → Y → K}
  {a b : (X → K) → S → K} {x : X → K}
  {A B H : Finset S}

def part (A B : Finset S) (f : Y → K) (a b : S → K) : Y ⊕ ↥A ⊕ ↥B → K :=
  Sum.elim f (Sum.elim (fun i => a i) (fun i => b i))

def tag {K : Type} [Zero K] (j : ↥H → S) (a : S → K) (i : S) : K :=
  if h : i ∈ H then a (j ⟨i,h⟩) else 0

def offset (Y : Type) (A B : Finset S) (j : ↥H → S) (a : S → K) :
    Y ⊕ ↥A ⊕ ↥B → K := part A B 0 0 (tag j a)

def mixed (A B : Finset S) (j : ↥H → S) (t : K)
    (f : Y → K) (a b : S → K) : Y ⊕ ↥A ⊕ ↥B → K :=
  part A B f a b - t • offset Y A B j a

theorem Tangent.part (d : Tangent p f a b x T) (A B : Finset S) :
    ∃ D : (X → K) →L[K] (Y ⊕ ↥A ⊕ ↥B → K),
      HasStrictFDerivAt (fun v => Spectrum.part A B (f v) (a v) (b v)) D x ∧
      ∀ v, D v = Spectrum.part A B (d.data v) (d.slope v) (d.vec v) := by
  let L : Y ⊕ ↥A ⊕ ↥B → (X → K) →L[K] K :=
    Sum.elim (fun i => (ContinuousLinearMap.proj i).comp d.data)
      (Sum.elim (fun i => (ContinuousLinearMap.proj i.val).comp d.slope)
                (fun i => (ContinuousLinearMap.proj i.val).comp d.vec))
  refine ⟨ContinuousLinearMap.pi L,?_,?_⟩
  · apply hasStrictFDerivAt_pi.mpr
    rintro (i|i|i)
    · exact hasStrictFDerivAt_pi'.mp d.d_data i
    · exact hasStrictFDerivAt_pi'.mp d.d_slope i.val
    · exact hasStrictFDerivAt_pi'.mp d.d_vec i.val
  · intro v
    funext i
    rcases i with i|i|i <;> rfl

theorem Tangent.offset (d : Tangent p f a b x T) (A B : Finset S) (j : ↥H → S) :
    ∃ D : (X → K) →L[K] (Y ⊕ ↥A ⊕ ↥B → K),
      HasStrictFDerivAt (fun v => Spectrum.offset Y A B j (a v)) D x := by
  have hd (i : Y ⊕ ↥A ⊕ ↥B) : ∃ L : (X → K) →L[K] K,
      HasStrictFDerivAt (fun v => Spectrum.offset Y A B j (a v) i) L x := by
    rcases i with i|i|i
    · exact ⟨_,hasStrictFDerivAt_const 0 x⟩
    · exact ⟨_,hasStrictFDerivAt_const 0 x⟩
    · change ∃ L : (X → K) →L[K] K, HasStrictFDerivAt (fun v => tag j (a v) i.val) L x
      by_cases hi : i.val ∈ H
      · simp only [tag,dif_pos hi]
        exact ⟨_,hasStrictFDerivAt_pi'.mp d.d_slope (j ⟨i,hi⟩)⟩
      · simp only [tag,dif_neg hi]
        exact ⟨_,hasStrictFDerivAt_const 0 x⟩
  choose L hL using hd
  exact ⟨ContinuousLinearMap.pi L,hasStrictFDerivAt_pi.mpr hL⟩

theorem Tangent.shear [CompleteSpace K] (d : Tangent p f a b x T)
    {L : Subfield K} (hl : Dense (L : Set K))
    (hd : Fintype.card X = Fintype.card Y + (#A+#B))
    (h : ∀ v, d.data v = 0 → (∀ i ∈ A, d.slope v i = 0) →
      (∀ i ∈ B, d.vec v i = 0) → v = 0) (j : ↥H → S) :
    ∃ t ∈ L, t ≠ 0 ∧ map (fun v => mixed A B j t (f v) (a v) (b v)) (𝓝 x) =
      𝓝 (mixed A B j t (f x) (a x) (b x)) := by
  obtain ⟨D,hD,hD'⟩ := d.part A B
  obtain ⟨E,hE⟩ := d.offset A B j
  refine small_shear hl hD hE ?_ (by simp only [Fintype.card_sum,Fintype.card_coe]; exact hd)
  intro v hv
  rw [hD'] at hv
  exact h v (funext fun i => congrFun hv (.inl i))
    (fun i hi => congrFun hv (.inr (.inl ⟨i,hi⟩)))
    (fun i hi => congrFun hv (.inr (.inr ⟨i,hi⟩)))

end Gross.Spectrum
