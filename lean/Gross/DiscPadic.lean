import Gross.DiscGood

/-! Specialization by a primitive representative over the local ring.
The output applies to arbitrary integral perturbations of the two residue charts. -/

noncomputable section
namespace Gross.Disc

open Function PadicInt
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6000

variable {K T : Type} [CommRing K] [CommRing T] {A : Coeff K} {g h i j : K}

lemma map_meets (f : K →+* T) (hn : meets A g h i j) :
    meets (applyMap A f) (f g) (f h) (f i) (f j) := by
  simp only [meets,pl,entry,applyMap,← map_mul,← map_add,← map_sub]
  simp only [meets,pl,entry] at hn
  rw [hn.1,hn.2.1,hn.2.2.1,hn.2.2.2.1,hn.2.2.2.2,map_zero]
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

lemma unmap_meets (f : K →+* T) (hf : Injective f)
    (hn : meets (applyMap A f) (f g) (f h) (f i) (f j)) :
    meets A g h i j := by
  simpa only [meets,pl,entry,applyMap,← map_mul,← map_add,← map_sub,
    map_eq_zero_iff f hf] using hn

lemma scale_entry (A : Coeff K) (s : Fin 6) (t g h i j : K) :
    entry A s (t*g) (t*h) (t*i) (t*j) = t*entry A s g h i j := by
  unfold entry
  ring

lemma scale_meets (t : K) (hn : meets A g h i j) :
    meets A (t*g) (t*h) (t*i) (t*j) := by
  simp only [meets,scale_entry,pl] at *
  obtain ⟨ha,hb,hc,hd,he⟩ := hn
  refine ⟨?_,?_,?_,?_,?_⟩
  · linear_combination t^2*ha
  · linear_combination t^2*hb
  · linear_combination t^2*hc
  · linear_combination t^2*hd
  · linear_combination t^2*he

variable {p : ℕ} [Fact p.Prime]

def incl (p : ℕ) [Fact p.Prime] : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom

lemma primitive {ι : Type} [Fintype ι] [Nonempty ι] (v : ι → ℚ_[p]) (hv : v ≠ 0) :
    ∃ t : ℚ_[p], ∃ u : ι → ℤ_[p], (∀ i, incl p (u i) = t * v i) ∧ ∃ k, u k = 1 := by
  obtain ⟨k,_,hk⟩ := Finset.exists_max_image Finset.univ (fun i => ‖v i‖)
    Finset.univ_nonempty
  have hne : v k ≠ 0 := by
    intro h
    apply hv
    funext i
    have hi := hk i (Finset.mem_univ _)
    rw [h,norm_zero] at hi
    exact norm_le_zero_iff.mp hi
  have hle (i) : ‖(v k)⁻¹ * v i‖ ≤ 1 := by
    rw [norm_mul,norm_inv,inv_mul_le_iff₀ (norm_pos_iff.mpr hne),mul_one]
    exact hk i (Finset.mem_univ _)
  exact ⟨_,fun i => ⟨_,hle i⟩,fun _ => rfl,k,Subtype.ext (inv_mul_cancel₀ hne)⟩

theorem specialize (R : Coeff ℤ_[p]) (hn : point (applyMap R (incl p))) :
    point (applyMap R toZMod) := by
  obtain ⟨g,h,i,j,hq,hn⟩ := hn
  let v : Fin 4 → ℚ_[p] := ![g,h,i,j]
  have hv : v ≠ 0 := fun h0 => hn ⟨congrFun h0 0,congrFun h0 1,congrFun h0 2,congrFun h0 3⟩
  obtain ⟨t,u,hu,k,hk⟩ := primitive v hv
  have hf : Injective (incl p) := fun _ _ h => Subtype.ext h
  have he : meets R (u 0) (u 1) (u 2) (u 3) := by
    apply unmap_meets (incl p) hf
    rw [hu,hu,hu,hu]
    exact scale_meets t hq
  refine ⟨_,_,_,_,map_meets toZMod he,?_⟩
  rintro ⟨h0,h1,h2,h3⟩
  have hz : ∀ m, toZMod (u m) = 0 := by
    intro m
    fin_cases m
    · exact h0
    · exact h1
    · exact h2
    · exact h3
  exact one_ne_zero ((map_one toZMod).symm.trans (hk ▸ hz k))

theorem bad_disc (R : Coeff ℤ_[233]) (h : applyMap R toZMod = bad (ZMod 233)) :
    ¬ point (applyMap R (incl 233)) := by
  intro hn
  exact obstruction (h ▸ specialize R hn)

theorem good_disc (R : Coeff ℤ_[233]) (h : applyMap R toZMod = good (ZMod 233)) :
    ∃ x, system (applyMap R (incl 233)) x = 0 := by
  obtain ⟨z,hz,_⟩ := disc_solution R h
  exact ⟨incl 233 ∘ z,by rw [← map_system,hz]; funext i; exact map_zero _⟩

end Gross.Disc
