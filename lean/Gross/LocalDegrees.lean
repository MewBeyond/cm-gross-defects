import Gross.Continuity

/-! The entire degree spectrum in every neighborhood on a fixed stratum of signed directions. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Module Matrix Finset Filter CrossBlock
open scoped Topology

variable {I F : Type} [Field F] [Fintype I] {l : ℕ} [Fact l.Prime] [Algebra F ℚ_[l]]
    {R : Matrix I I ℚ_[l]} {x : I → ℚ_[l]} {p : I} {α β γ : ℕ}

def occurs (F : Type) [Field F] [Algebra F ℚ_[l]] (R : Matrix I I ℚ_[l])
    (x : I → ℚ_[l]) (p : I) (α β γ : ℕ) (V : Set (I → ℚ_[l])) : Prop :=
  ∃ y ∈ V, y p = 1 ∧ same R x y ∧
    defect (signed R.mulVecLin) (0,y) = defect (signed R.mulVecLin) (0,x) ∧
    finrank ℚ_[l] (relaxed (signed R.mulVecLin) (0,y)) =
      finrank ℚ_[l] (relaxed (signed R.mulVecLin) (0,x)) ∧
    ExactCost F (ratio R y) α ∧ ExactCost F (keep y y) β ∧
      ExactCost F (Sum.elim (ratio R y) (keep y y)) γ

def permits (R : Matrix I I ℚ_[l]) (x : I → ℚ_[l]) (α β γ : ℕ) : Prop :=
  let k := defect (signed R.mulVecLin) (0,x)+1
  let w := finrank ℚ_[l] (relaxed (signed R.mulVecLin) (0,x))
  let z := Fintype.card (Silent R.mulVecLin x)
  allowed (Fintype.card (Active x)) k (k*(k+z)+(w-z)*(w-k)) α β γ

lemma width (hg : Generic F R) (hx : x ≠ 0) :
    finrank ℚ_[l] (relaxed (signed R.mulVecLin) (0,x)) =
      finrank ℚ_[l] (solution (other R x) (ratio R x)) + Fintype.card (Silent R.mulVecLin x) := by
  rw [weak_anti hg.injective hx,weak_size]

omit [Fintype I] in
lemma nonzero {x : I → ℚ_[l]} (hp : x p = 1) : x ≠ 0 :=
  fun he => one_ne_zero (hp.symm.trans (congrFun he p))

lemma own (R : Matrix I I ℚ_[l]) (x : I → ℚ_[l]) :
    keep x x ∈ solution (block R x) (ratio R x) :=
  (restricted_iff R x (fun _ e => e)).mp (self_mem _ _)

lemma permitted (hg : Generic F R) {V : Set (I → ℚ_[l])} (ho : occurs F R x p α β γ V) :
    permits R x α β γ := by
  obtain ⟨y,_,hp,hs,hk,hw,ha,hb,hγ⟩ := ho
  have ha' : Active x = Active y := congrArg Subtype (funext fun i => propext (hs.1 i))
  have hz : Silent R.mulVecLin x = Silent R.mulVecLin y :=
    congrArg Subtype (funext fun i => propext (hs.2 i))
  let j : Active y := ⟨p,by rw [hp]; exact one_ne_zero⟩
  have h := necessary (generic_pair R y hg) (fun _ _ => rfl)
    (own R y) (fun i => i.2) (show keep y y j = 1 from hp) rfl rfl ha hb hγ
  unfold permits
  dsimp only
  rw [← hk,← hw,support_formula R y hg.injective (nonzero hp),width hg (nonzero hp),
    Fintype.card_congr (Equiv.cast ha'),Fintype.card_congr (Equiv.cast hz),
    Nat.add_sub_cancel]
  exact h

theorem local_degrees [Countable F] (hg : Generic F R) (hp : x p = 1)
    (V : Set (I → ℚ_[l])) (hV : V ∈ 𝓝 x) :
    permits R x α β γ ↔ occurs F R x p α β γ V := by
  refine ⟨fun h => ?_,permitted hg⟩
  let i : Active x := ⟨p,by rw [hp]; exact one_ne_zero⟩
  obtain ⟨W,hW,hs⟩ := stable R x hV
  have e := spectrum (α := α) (β := β) (γ := γ)
    (generic_pair R x hg) (fun _ _ => rfl) (own R x)
    (fun j => j.2) (show keep x x i = 1 from hp) rfl rfl W hW
  dsimp only [permits] at h
  rw [support_formula R x hg.injective (nonzero hp),width hg (nonzero hp),Nat.add_sub_cancel] at h
  obtain ⟨a,v,hw,hv,hn,he,hl,hr,ha,hb,hγ⟩ := e.mp h
  obtain ⟨hv',hs'⟩ := hs a v hw hv hn
  let y := Gross.pad x v
  have hy : y p = 1 := (congrFun (keep_pad x v) i).trans he
  obtain ⟨hc,hd,h1,h2,h3⟩ := on_stratum hs' rfl hv hn hl hr ha hb hγ
  have hz : Silent R.mulVecLin x = Silent R.mulVecLin y :=
    congrArg Subtype (funext fun j => propext (hs'.2 j))
  refine ⟨y,hv',hy,hs',?_,?_,h1,h2,h3⟩
  · exact Nat.add_right_cancel ((support_formula R y hg.injective (nonzero hy)).trans
      (hc.trans (support_formula R x hg.injective (nonzero hp)).symm))
  · rw [width hg (nonzero hy),width hg (nonzero hp),hd,Fintype.card_congr (Equiv.cast hz)]

end Gross.Spectrum
