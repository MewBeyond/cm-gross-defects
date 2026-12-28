import Gross.Cover
import Gross.ExactTriple

/-! Realizing all three prescribed degrees while preserving normalization and both nullities. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Submodule Finset CrossBlock Filter
open scoped Topology

variable {S Z K F : Type} [Fintype S] [Fintype Z] [NontriviallyNormedField K]
    [CharZero K] [CompleteSpace K] [Field F] [Algebra F K] [Countable F]
    {B C : Matrix (S ⊕ Z) S K} {v a : S → K} {p : S} {k t α β γ : ℕ}

def allowed (s k q α β γ : ℕ) : Prop :=
  q ≤ α ∧ α ≤ s ∧ q-k ≤ β ∧ β < s ∧ s+(q-k) ≤ γ ∧ γ ≤ α+β

theorem nearby (hd : Dense (known F (∅ : Set K) : Set K))
    (hf : AlgebraicIndependent F (entries B C)) (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B a) (hn : ∀ i, v i ≠ 0) (hp : v p = 1)
    (hl : finrank K (solution B a) = k) (hr : finrank K (solution C a) = t)
    (h : allowed (Fintype.card S) k (price k t (Fintype.card Z)) α β γ)
    {V : Set ((S → K) × (S → K))} (hV : V ∈ 𝓝 (a,v)) :
    ∃ a' v' : S → K, (a',v') ∈ V ∧ v' ∈ solution B a' ∧ (∀ i, v' i ≠ 0) ∧ v' p = 1 ∧
      finrank K (solution B a') = k ∧ finrank K (solution C a') = t ∧
      ExactCost F a' α ∧ ExactCost F v' β ∧ ExactCost F (Sum.elim a' v') γ := by
  obtain ⟨J,H,inst,inst',d,x,he,ha,hb,ho,he1,he2,h1,h2⟩ := cover hc hv hp
  letI := inst
  letI := inst'
  have hk : 0 < k := by
    rw [← hl,← he1]
    exact card_pos.mpr ⟨_,d.hp⟩
  have hg := Bilateral.gap B C a hc
  have hg' := Bilateral.gap C B a (fun i j => (hc j i).symm)
  rw [hl,hr] at hg hg'
  have ho' : AlgebraicIndependent F (d.output x) := ho.symm ▸ hf
  have hn' (i) : d.vector x i ≠ 0 := by rw [hb]; exact hn i
  obtain ⟨D⟩ := d.tangent h1 h2 hn' ho'
  obtain ⟨ha',ha'',hb',hb'',hγ,hγ'⟩ := h
  obtain ⟨r,l,u,c,hb0,hm,hs,hα,hβ,hγ0,hc0⟩ :=
    allocation hk (Bilateral.price_ge hk) ha' ha'' hb' hb'' hγ hγ'
  have hk' := he1.trans hl
  have ht' := he2.trans hr
  obtain ⟨hM,hX⟩ := d.counts Z (by rw [hk',ht']; exact hg)
  rw [hk',ht'] at hX
  rw [hk'] at hM
  have hm' : ∀ᶠ y in 𝓝 x, (d.slope y,d.vector y) ∈ V :=
    (D.d_slope.continuousAt.prodMk D.d_vec.continuousAt) (by simpa [ha,hb] using hV)
  have hv' : ∀ᶠ y in 𝓝 x, ∀ i, d.vector y i ≠ 0 :=
    eventually_all.mpr fun i => (hasStrictFDerivAt_pi'.mp D.d_vec i).continuousAt.eventually_ne
      (hn' i)
  obtain ⟨E,y,⟨hy,hy'⟩,ho'',he',hi,hr',hl',hu',hc'⟩ :=
    assign D ho' hd (r := r) (h := l) (u := u) (c := c)
      (by omega) (by omega) hs (Filter.inter_mem hm' hv')
  rw [ho] at ho'' hi
  obtain ⟨hm1,hm2,hm3⟩ := d.limits hc ho''
  rw [hk'] at hm2
  rw [ht'] at hm3
  refine ⟨d.slope y,d.vector y,hy,hm1,hy',by rw [← he,d.vector_one],?_⟩
  exact exact_triple E he' (d.vector_one y) hi hc hm1 hy' hk hg hg' hm2 hm3
    (by omega) (by omega) (by omega) (by omega)

end Gross.Spectrum
