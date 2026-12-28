import Gross.RootCubes
import Gross.RootBudget

/-! Separation by zero-cost steps of a block whose sum is present. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

variable {E B : IntermediateField ℚ K}
    {α : Type} [DecidableEq α] {v : α → K} {i j k : α}

def HasUnity (E : IntermediateField ℚ K) : Prop := ∃ w : K, w ∈ E ∧ w^2+w+1 = 0

lemma HasUnity.up (h : HasUnity E) (he : E ≤ B) : HasUnity B := by
  obtain ⟨w,hm,hw⟩ := h
  exact ⟨w,he hm,hw⟩

lemma split_three [IsAlgClosed K] (hE : HasUnity E) (hB : E ≤ B)
    (hiB : v i ∈ B) (hjB : v j ∈ B) (hkB : v k ∈ B)
    (ha : ∀ t, IsAlgebraic E (v t))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : symmetric v {i,j,k} E)
    (he : v i + v j + v k ∈ E) :
    ∃ D, PureTower E [0,0,0] D ∧ E ≤ D ∧ D ≤ B ∧ v i ∈ D ∧ v j ∈ D ∧ v k ∈ D := by
  obtain ⟨w,hm,hw⟩ := hE
  have hp := swaps_cubes hw hm hij hik hjk h
  have ha' := alg_coord hm (ha i) (ha j) (ha k)
  have hb' := alg_coord hm (ha i) (ha k) (ha j)
  obtain ⟨t,hx,hy⟩ := split_pair ha' hb' hp
  have axB := coord_mem (hB hm) hiB hjB hkB
  have ayB := coord_mem (hB hm) hiB hkB hjB
  have hdiff := B.sub_mem (B.toSubfield.pow_mem axB 3) (B.toSubfield.pow_mem ayB 3)
  obtain ⟨D,u,hl,hD,ax,ay⟩ := cube_two hx hy (extend_le hB hdiff) axB ayB
  have hd := (step_extend _ _).le.trans hl
  exact ⟨D,t.append u,hd,hD,all_three hw (hd hm) (hd he) ax ay⟩

theorem split_block [IsAlgClosed K] (hB : E ≤ B) (ha : ∀ t, IsAlgebraic E (v t))
    {s : Finset α} (hs : s.card ≤ 3) (h : symmetric v s E)
    (he : (∑ i ∈ s, v i) ∈ E) (hE : s.card = 3 → HasUnity E) (hsB : ∀ i ∈ s, v i ∈ B) :
    ∃ D ds, PureTower E ds D ∧ E ≤ D ∧ D ≤ B ∧ (∀ a ∈ ds, a = 0) ∧ ∀ i ∈ s, v i ∈ D := by
  rcases (show s.card = 0 ∨ s.card = 1 ∨ s.card = 2 ∨ s.card = 3 by omega) with h0|h1|h2|h3
  · rw [Finset.card_eq_zero.mp h0]
    exact ⟨E,[],.empty E,le_rfl,hB,by simp⟩
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp h1
    simp only [Finset.sum_singleton] at he
    exact ⟨E,[],.empty E,le_rfl,hB,by simp [he]⟩
  · obtain ⟨i,j,_,rfl⟩ := Finset.card_eq_two.mp h2
    obtain ⟨u,hu,hv⟩ := split_pair (ha i) (ha j) (swaps_pair h)
    exact ⟨_,[0],u,(step_extend _ _).le,
      extend_le hB (B.sub_mem (hsB _ (by simp)) (hsB _ (by simp))),by simp [hu,hv]⟩
  have ready := hE h3
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp h3
  have hm : v i + v j + v k ∈ E := by simpa [hij,hik,hjk,add_assoc] using he
  obtain ⟨D,u,hl,hD,hx,hy,hz⟩ := split_three ready hB
    (hsB i (by simp)) (hsB j (by simp)) (hsB k (by simp)) ha hij hik hjk h hm
  exact ⟨D,[0,0,0],u,hl,hD,by simp [hx,hy,hz]⟩

end Gross.LogTower
