import Gross.MinWitness

/-! Descend a singular-form witness through the third-weight quotient. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {n : ℕ} {D : M4 (Coeff n)} (B : Data D)

variable (h : Fits (atPrime n) true B) (z : F)

include h in
lemma probe_wedge (η : Dual F (Vec F)) (u v w : Vec (Coeff n)) :
    probe n z η (purePair (value B v w) u) =
      η (reduce n ∘ u) * pair S 1 z (reduce n ∘ v) (reduce n ∘ w) := by
  rw [probe_tensor,linear S]
  simp only [value,reduces_pair B h,map_one,map_zero,one_mul,S]

lemma low_mix (x y : Vec (Coeff n)) (c : Coeff n × Coeff n) :
    reduce n ∘ mix x y c = mix (reduce n ∘ x) (reduce n ∘ y) (reduce n c.1,reduce n c.2) := by
  funext i
  simp only [mix,Function.comp_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,map_add,map_mul]

include h in
theorem singular_third (hz : S.pol z = 0) (x y : Vec (Coeff n))
    (he : pair S 1 z (reduce n ∘ x) (reduce n ∘ y) = 0) :
    ¬ Subsingleton (Third B x y) := by
  obtain ⟨η,hs,hx,hy,hη⟩ := minus_character S hz _ _ he
  have hl : relations3 B x y ≤ testKernel n z η := by
    apply Submodule.span_le.mpr
    intro r hr
    change probe n z η r = 0
    rcases hr with ⟨u,⟨a,rfl⟩,t,rfl⟩|⟨u,rfl⟩|⟨u,v,w,rfl⟩
    · rw [probe_tensor,low_mix,mix,map_add,map_smul,map_smul,hx,hy]
      simp
    · rw [probe_wedge B h,he,mul_zero]
    rw [cyclic,probe_add,probe_sub,probe_wedge B h,probe_wedge B h,probe_wedge B h]
    exact hη _ _ _
  intro ht
  obtain ⟨u,hu⟩ := hs 1
  let v := sectionAt n ∘ u
  have hv : reduce n ∘ v = u := funext fun i => section_eq n (u i)
  have hm : purePair (1,0) v ∈ relations3 B x y := by
    rw [← ker_mkQ (relations3 B x y),LinearMap.mem_ker]
    exact ht.elim _ _
  have hh : probe n z η (purePair (1,0) v) = 0 := hl hm
  rw [probe_tensor,hv,hu,map_one,map_zero,mul_zero,add_zero,mul_one] at hh
  exact one_ne_zero hh

include h in
theorem split_if (x y : Vec (Coeff n)) (ht : Subsingleton (Third B x y)) :
    test B x y := by
  rw [reduces_test B h,split_test]
  constructor
  · rw [← project_area S root₁]
    exact isUnit_iff_ne_zero.mpr fun he => singular_third B h 66 root₁ x y he ht
  rw [← project_area S root₂]
  exact isUnit_iff_ne_zero.mpr fun he => singular_third B h 71 root₂ x y he ht

theorem nonsplit_if (hf : Fits (atPrime n) false B) (x y : Vec (Coeff n))
    (hc : Nat.card (Second (value B x y)) = Nat.card (Coeff n)) :
    test B x y := by
  rw [reduces_test B hf,test,anisotropic _ (fit false)]
  have hu := (second_size B x y).2 hc
  simp only [reduce_unit,reduces_pair B hf,map_one,map_zero] at hu
  intro he
  obtain ⟨ha,hb⟩ := Prod.mk_eq_zero.mp he
  rw [neg_eq_zero] at ha
  rcases hu with hu|hu
  · exact hu.ne_zero hb
  exact hu.ne_zero ha

end Gross.Minimum
