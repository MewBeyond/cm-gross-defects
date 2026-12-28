import Gross.Chart

/-! Two projective lines in coordinates. The point at infinity is none.
The witnesses for the lines and the deleted parameters are explicit. -/

noncomputable section
namespace Gross
namespace Lines

open scoped Classical
set_option autoImplicit false

variable {K : Type} [Field K]

abbrev Space (K : Type) := (K × K) × (K × K)

def point (z : K) : Option K → Space K
  | none => (0,(1,z))
  | some t => ((1,z),t • (1,z))

def deleted (l : K) : Finset (Option K) := {none,some 0,some (-1),some (-l⁻¹)}

def part (T : Binary K) (z : K) (v : Space K) :=
  ∃ t ∉ deleted (T.valAt z), ∃ a : K, a ≠ 0 ∧ v = a • point z t

def lies (z : K) (v : Space K) := v.1.2 = v.1.1 * z ∧ v.2.2 = v.2.1 * z

lemma lies_point (z : K) (t : Option K) (a : K) : lies z (a • point z t) := by
  cases t <;> simp [lies,point,mul_assoc]

lemma covers (z : K) (v : Space K) (hv : v ≠ 0) (h : lies z v) :
    ∃ t : Option K, ∃ a : K, a ≠ 0 ∧ v = a • point z t := by
  obtain ⟨⟨u,b⟩,w,c⟩ := v
  change b = u*z ∧ c = w*z at h
  obtain ⟨rfl,rfl⟩ := h
  by_cases hu : u = 0
  · subst u
    refine ⟨none,w,fun e => hv (by simp [e]),?_⟩
    simp [point]
  · refine ⟨some (w/u),u,hu,?_⟩
    simp [point,← mul_assoc,mul_div_cancel₀ _ hu]

lemma point_unique (z : K) (t u : Option K) (h : Along K (point z t) (point z u)) :
    t = u := by
  obtain ⟨a,ha⟩ := h
  have h₁ := congrArg (fun v : Space K => v.1.1) ha
  have h₂ := congrArg (fun v : Space K => v.2.1) ha
  cases t <;> cases u <;> simp [point] at h₁ h₂ ⊢
  · simp [← h₁] at h₂
  · simpa [← h₁] using h₂.symm

lemma disjoint {z w : K} (h : z ≠ w) (v : Space K) (hz : lies z v) (hw : lies w v) :
    v = 0 := by
  have h₁ := (mul_eq_mul_left_iff.mp (hz.1.symm.trans hw.1)).resolve_left h
  have h₂ := (mul_eq_mul_left_iff.mp (hz.2.symm.trans hw.2)).resolve_left h
  exact Prod.ext (Prod.ext h₁ (by rw [hz.1,h₁,zero_mul];rfl))
    (Prod.ext h₂ (by rw [hz.2,h₂,zero_mul];rfl))

lemma count {l : K} (hl : l ≠ 0) (h₁ : l ≠ 1) : (deleted l).card = 4 := by
  have he : -1 ≠ -l⁻¹ := fun h => h₁ (inv_eq_one.mp (neg_injective h).symm)
  simp [deleted,hl,he]

lemma part_iff (T : Binary K) (z : K) (h : T.valAt z ≠ 0) (u v : K × K) :
    part T z (u,v) ↔ ∃ t : K, u.1 ≠ 0 ∧ u = u.1 • (1,z) ∧
      v = t • u ∧ Admissible (T.valAt z) t := by
  constructor
  · rintro ⟨_|t,ht,a,ha,he⟩
    · simp [deleted] at ht
    · have hu : u = a • (1,z) := congrArg Prod.fst he
      have hv : v = a • (t • (1,z)) := congrArg Prod.snd he
      have hp : u.1 = a := by simp [hu]
      refine ⟨t,hp ▸ ha,by rw [hp];exact hu,by rw [hu,hv,smul_comm],?_⟩
      simpa [deleted,punctures h] using ht
  · rintro ⟨t,hu,he,rfl,ht⟩
    refine ⟨some t,by simpa [deleted,punctures h] using ht,u.1,hu,?_⟩
    exact Prod.ext he ((congrArg (t • ·) he).trans (smul_comm _ _ _))

variable [CharZero K]

def Classified (A : (Four → K) →ₗ[K] (Four → K)) (D : Blocks (localPair A))
    (T : Binary K) : Prop :=
  ∃ z w : K, z ≠ w ∧ (deleted (T.valAt z)).card = 4 ∧
    (deleted (T.valAt w)).card = 4 ∧
    (∀ v, lies z v → lies w v → v = 0) ∧
    ∀ a x, ((a,x) : K × (Four → K)) ≠ 0 → defect (signed A) (a,x) =
      if a = 0 ∧ (part T z (D.coord x) ∨ part T w (D.coord x)) then 1 else 0

theorem split (A : (Four → K) →ₗ[K] (Four → K)) (hi : Function.Injective A)
    (D : Blocks (localPair A)) (T : Binary K) (hT : D.transv.toLinearMap = T.linear)
    (hb : T.b ≠ 0) (hd : T.disc ≠ 0) (hr : ∃ w : K, w^2 = T.disc) : Classified A D T := by
  obtain ⟨r,hr⟩ := hr
  obtain ⟨hn,he⟩ := T.two_lines hb hd hr
  have reg (z : K) (hz : T.eqn z = 0) : T.valAt z ≠ 0 ∧ T.valAt z ≠ 1 := by
    apply D.eigen_regular (w := (1,z)) (by simp)
    change D.transv.toLinearMap (1,z) = _
    rw [hT]
    exact (T.eigenpair _ _).mpr ⟨hz,rfl⟩
  have h₁ := reg (T.slope r) ((he _).mpr (Or.inl rfl))
  have h₂ := reg (T.slope (-r)) ((he _).mpr (Or.inr rfl))
  refine ⟨_,_,hn,count h₁.1 h₁.2,count h₂.1 h₂.2,disjoint hn,?_⟩
  intro a x hx
  rw [octic A hi D a x hx,hT,T.parametric hb]
  have h (u v : K × K) : (∃ z t, T.eqn z = 0 ∧ u.1 ≠ 0 ∧ u = u.1 • (1,z) ∧
      v = t • u ∧ Admissible (T.valAt z) t) ↔
      part T (T.slope r) (u,v) ∨ part T (T.slope (-r)) (u,v) := by
    rw [part_iff _ _ h₁.1,part_iff _ _ h₂.1]
    constructor
    · rintro ⟨z,t,hz,hy⟩
      rcases (he z).mp hz with rfl|rfl
      · exact Or.inl ⟨t,hy⟩
      · exact Or.inr ⟨t,hy⟩
    · rintro (⟨t,hy⟩|⟨t,hy⟩)
      · exact ⟨_,t,(he _).mpr (Or.inl rfl),hy⟩
      · exact ⟨_,t,(he _).mpr (Or.inr rfl),hy⟩
  simp only [h]

end Lines
end Gross
