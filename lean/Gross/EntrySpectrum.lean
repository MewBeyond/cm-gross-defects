import Gross.EntryChart

/-! Hold one list of matrix positions fixed while varying the prescribed
degrees, the set of zero increases and the neighborhood. -/

noncomputable section
namespace Gross.Spectrum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Module Submodule Finset Filter
open scoped Topology

open CrossBlock Entries

variable {S Z K F : Type} [Fintype S] [Fintype Z] [NontriviallyNormedField K]
    [CharZero K] [CompleteSpace K] [Field F] [Algebra F K] [Countable F]
    {B C : Matrix (S ⊕ Z) S K} {v a : S → K} {p : S} {k t : ℕ}

theorem entry_spectrum (hd : Dense (known F (∅ : Set K) : Set K))
    (hf : AlgebraicIndependent F (entries B C)) (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B a) (hn : ∀ i, v i ≠ 0) (hp : v p = 1)
    (hl : finrank K (solution B a) = k) (hr : finrank K (solution C a) = t)
    : ∃ (P : Type) (inst : Fintype P), letI := inst; ∃ g : P → Keys S Z,
      Fintype.card P + (Fintype.card S + (price k t (Fintype.card Z) - k)) =
        Fintype.card (Keys S Z) ∧
      ∀ α β γ, allowed (Fintype.card S) k (price k t (Fintype.card Z)) α β γ →
        ∀ M : Finset P, #M + (Fintype.card S + (price k t (Fintype.card Z) - k)) ≤ γ →
        ∀ V : Set ((S → K) × (S → K)), V ∈ 𝓝 (a,v) →
        ∃ a' v' : S → K, (a',v') ∈ V ∧ v' ∈ solution B a' ∧ (∀ i, v' i ≠ 0) ∧ v' p = 1 ∧
          finrank K (solution B a') = k ∧ finrank K (solution C a') = t ∧
          ExactCost F a' α ∧ ExactCost F v' β ∧ ExactCost F (Sum.elim a' v') γ ∧
          Table F (Sum.elim a' v') (entries B C ∘ g) M γ ∧
          (∀ W : Subfield K, (∀ i, Sum.elim a' v' i ∈ W) →
            (∀ i, entries B C (g i) ∈ W) → ∀ i, entries B C i ∈ W) ∧
          (#M + (Fintype.card S + (price k t (Fintype.card Z) - k)) = γ →
            ∀ i, Sum.elim a' v' i ∈ known F (Set.range (entries B C))) := by
  obtain ⟨J,H,inst,inst',d,x,he,ha,hb,ho,he1,he2,h1,h2⟩ := cover hc hv hp
  letI := inst
  letI := inst'
  have hk : 0 < k := by
    rw [← hl,← he1]
    exact card_pos.mpr ⟨_,d.hp⟩
  have hg := Bilateral.gap B C a hc
  rw [hl,hr] at hg
  have ho' : AlgebraicIndependent F (d.output x) := ho.symm ▸ hf
  have hn' (i) : d.vector x i ≠ 0 := by rw [hb]; exact hn i
  obtain ⟨D⟩ := d.tangent h1 h2 hn' ho'
  obtain ⟨b,j,hwin⟩ := d.windows h1 h2
  have hk' := he1.trans hl
  have ht' := he2.trans hr
  have hkept := d.kept_size (Z := Z) (by rw [hk',ht']; exact hg)
  rw [hk',ht'] at hkept
  refine ⟨d.Kept Z,inferInstance,d.stored b j,hkept,?_⟩
  intro α β γ h M hcard V hV
  obtain ⟨ha',ha'',hb',hb'',hγ,hγ'⟩ := h
  obtain ⟨r,l,u,c,hb0,hm,hs,hα,hβ,hγ0,hc0⟩ :=
    allocation hk (Bilateral.price_ge hk) ha' ha'' hb' hb'' hγ hγ'
  obtain ⟨hM,hX⟩ := d.counts Z (by rw [hk',ht']; exact hg)
  rw [hk',ht'] at hX
  rw [hk'] at hM
  have hm' : ∀ᶠ y in 𝓝 x, (d.slope y,d.vector y) ∈ V :=
    (D.d_slope.continuousAt.prodMk D.d_vec.continuousAt) (by simpa [ha,hb] using hV)
  have hv' : ∀ᶠ y in 𝓝 x, ∀ i, d.vector y i ≠ 0 :=
    eventually_all.mpr fun i => (hasStrictFDerivAt_pi'.mp D.d_vec i).continuousAt.eventually_ne
      (hn' i)
  let P := d.output x ∘ d.stored b j
  obtain ⟨E,y,⟨⟨hy,hy'⟩,hu,hj⟩,ho'',he',hi,hr',hl',hu',hc'⟩ :=
    assign_using D hd (r := r) (h := l) (u := u) (c := c)
      (P := fun _ w => labels F (d.output x) P M w) (by omega)
      (fun e h => populate ho' hd (by rw [Fintype.card_coe,h]; omega))
      (by omega) hs ((hm'.and hv').and hwin)
  change labels F (d.output x) (d.output x ∘ d.stored b j) M (E.extra (d.vector y)) at hi
  rw [← ho''] at hi
  have hfy := ho''.trans ho
  have hm1 := (d.limits hc hfy).1
  obtain ⟨hm2,hm3⟩ := d.exact_ranks hc hfy hu hj
  have hh := d.table E hu hj he' hi (α := α) (β := β) (γ := γ)
    (by omega) (by omega) (by omega) (by omega)
  dsimp only at hh
  rw [hfy] at hh
  refine ⟨d.slope y,d.vector y,hy,hm1,hy',by rw [← he,d.vector_one],hm2.trans hk',
    hm3.trans ht',hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,?_,?_⟩
  · intro W hw hs'
    rw [← hfy] at hs' ⊢
    exact d.reconstruct b j y W hu hj (fun i => hw (.inl i)) (fun i => hw (.inr i)) hs'
  exact fun ht => hh.2.2.2.2 (by omega)

variable {α β γ : ℕ}

theorem matrix_points (hd : Dense (known F (∅ : Set K) : Set K))
    (hf : AlgebraicIndependent F (entries B C)) (hc : ∀ i j, B (.inl i) j = C (.inl j) i)
    (hv : v ∈ solution B a) (hn : ∀ i, v i ≠ 0) (hp : v p = 1)
    (hl : finrank K (solution B a) = k) (hr : finrank K (solution C a) = t)
    (h : allowed (Fintype.card S) k (price k t (Fintype.card Z)) α β γ)
    {V : Set ((S → K) × (S → K))} (hV : V ∈ 𝓝 (a,v)) :
    ∃ a' v' : S → K, (a',v') ∈ V ∧ v' ∈ solution B a' ∧ (∀ i, v' i ≠ 0) ∧ v' p = 1 ∧
      finrank K (solution B a') = k ∧ finrank K (solution C a') = t ∧
      ExactCost F a' α ∧ ExactCost F v' β ∧ ExactCost F (Sum.elim a' v') γ ∧
      ∀ i, Sum.elim a' v' i ∈ known F (Set.range (entries B C)) := by
  obtain ⟨P,inst,g,hs,hg⟩ := entry_spectrum hd hf hc hv hn hp hl hr
  letI := inst
  have hm : γ - (Fintype.card S + (price k t (Fintype.card Z) - k)) ≤ #(univ : Finset P) := by
    rw [card_univ]
    have hn : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨p⟩
    have hy : 2 * Fintype.card S - 1 ≤ Fintype.card (Keys S Z) := by
      simp only [Keys,Fintype.card_sum,Fintype.card_prod]
      have h₀ := Nat.le_mul_of_pos_right (Fintype.card S) hn
      have ht : 2 * Fintype.card S ≤ Fintype.card S * Fintype.card S + 1 := by nlinarith
      rw [add_mul]
      omega
    unfold allowed at h
    omega
  obtain ⟨M,_,hm⟩ := Finset.exists_subset_card_eq hm
  have hh : #M + (Fintype.card S + (price k t (Fintype.card Z) - k)) = γ := by
    unfold allowed at h; omega
  obtain ⟨a',v',hV',he,hn',hp',hl',hr',ha,hb,hc,_,_,hh'⟩ := hg α β γ h M hh.le V hV
  exact ⟨a',v',hV',he,hn',hp',hl',hr',ha,hb,hc,hh' hh⟩

end Gross.Spectrum
