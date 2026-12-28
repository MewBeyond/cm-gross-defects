import Gross.ChoiceEnds

/-! Reduction of the two-dimensional dual test to thinness for selected pairs of coordinates. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I G : Type} [Field K] [AddCommGroup G] [Module K G]
    {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

variable [Fintype I] [FiniteDimensional K G] [∀ i, FiniteDimensional K (E i)]

variable (π : (Π i, E i) →ₗ[K] G)

def reduce (i : I) : Dual K G →ₗ[K] K × K :=
  if h : finrank K (E i) = 2 then
    (LinearEquiv.ofFinrankEq (Dual K (E i)) (K × K) (by
      rw [Subspace.dual_finrank_eq,h,Module.finrank_prod]
      simp)).toLinearMap.comp (col π i).dualMap
  else 0

omit [Fintype I] [FiniteDimensional K G] in
lemma pair_aux (i : I) (Y : Submodule K (Dual K G)) (h : finrank K (E i) = 2)
    (hL : ∃ w, ∀ x ∈ Y, Along K w (reduce π i x)) :
    finrank K (rows π Y i) < finrank K (E i) := by
  let e := LinearEquiv.ofFinrankEq (Dual K (E i)) (K × K)
    (by rw [Subspace.dual_finrank_eq,h,Module.finrank_prod]; simp)
  obtain ⟨w,hw⟩ := hL
  have hle : rows π Y i ≤ K ∙ e.symm w := by
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨a,ha⟩ := hw y hy
    rw [reduce,dif_pos h] at ha
    change e ((col π i).dualMap y) = a • w at ha
    apply along_span.mp
    exact ⟨a,e.injective (by rw [ha,map_smul,e.apply_symm_apply])⟩
  have h1 := finrank_mono hle
  by_cases hn : e.symm w = 0
  · rw [hn,span_singleton_eq_bot.mpr rfl,finrank_bot] at h1
    omega
  rw [finrank_span_singleton hn] at h1
  omega

lemma by_pairs (hd : finrank K G = Fintype.card I)
    (he : ∀ i, 2 ≤ finrank K (E i)) (S : Finset I)
    (hs : ∀ i, i ∉ S → 3 ≤ finrank K (E i))
    (b : ℕ) (hm : need b 2 ≤ S.card) (hn : S.card+2 ≤ Fintype.card I+b+1) :
    feasible π 2 := by
  obtain ⟨Y,hy,ht⟩ := thin_exists (fun i : ↥S => reduce π i.val) b 2
    (by simpa using hm) (by
      rw [Subspace.dual_finrank_eq,Fintype.card_coe,hd]
      exact hn)
  apply lower π (Y := Y) _ (by omega)
  intro i
  have hi := he i
  by_cases h : finrank K (E i) = 2
  · have hmem : i ∈ S := by
      by_contra hh
      have := hs i hh
      omega
    exact pair_aux π i Y h (ht ⟨i,hmem⟩)
  have := bound π Y i
  omega

theorem many_pairs (hd : finrank K G = Fintype.card I)
    (he : ∀ i, 2 ≤ finrank K (E i)) (hg : 5 ≤ Fintype.card I) :
    feasible π 2 := by
  apply by_pairs π hd he Finset.univ (by simp) 1
  · rw [Finset.card_univ]
    exact hg
  rw [Finset.card_univ]

theorem extra_degree (hd : finrank K G = Fintype.card I)
    (he : ∀ i, 2 ≤ finrank K (E i)) (hg : 3 ≤ Fintype.card I)
    (a : I) (ha : 3 ≤ finrank K (E a)) :
    feasible π 2 := by
  let S := Finset.univ.erase a
  have h : S.card = Fintype.card I - 1 := by simp [S]
  refine by_pairs π hd he S ?_ 0 ?_ ?_
  · intro i hi
    have hi' : i = a := by simpa [S] using hi
    rwa [hi']
  · change 2 ≤ S.card
    omega
  omega

end Gross.Choice
