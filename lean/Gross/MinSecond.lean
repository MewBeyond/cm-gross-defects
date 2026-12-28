import Gross.TripleAnnihilator

/-! A primitive equation gives a cyclic quotient of the second weight. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

/-- The two evaluations of the basis of alternating forms. -/
def value (B : Data M) (x y : Vec R) : R × R := (pair B 1 0 x y,pair B 0 1 x y)

abbrev Second (w : R × R) := (R × R) ⧸ (R ∙ w)

def row (X Y : R) : (R × R) →ₗ[R] R where
  toFun v := X*v.1 + Y*v.2
  map_add' v w := by simp only [Prod.fst_add,Prod.snd_add]; ring
  map_smul' c v := by
    change X*(c*v.1) + Y*(c*v.2) = c * (X*v.1+Y*v.2)
    ring

variable {w : R × R} {X Y : R}

def descend (h : X*w.1 + Y*w.2 = 0) : Second w →ₗ[R] R :=
  (R ∙ w).liftQ (row X Y) ((span_singleton_le_iff_mem _ _).mpr
    (LinearMap.mem_ker.mpr h))

lemma onto (h : X*w.1 + Y*w.2 = 0) (hu : IsUnit X ∨ IsUnit Y) :
    Surjective (descend h) := by
  intro c
  rcases hu with hX|hY
  · obtain ⟨a,ha⟩ := select_scalar (b := c) hX
    refine ⟨(R ∙ w).mkQ (a,0),?_⟩
    change X*a+Y*0 = c
    rw [ha,mul_zero,add_zero,mul_comm]
  obtain ⟨a,ha⟩ := select_scalar (b := c) hY
  refine ⟨(R ∙ w).mkQ (0,a),?_⟩
  change X*0+Y*a = c
  rw [ha,mul_zero,zero_add,mul_comm]

lemma primitive (h : X*w.1 + Y*w.2 = 0) (hu : IsUnit X ∨ IsUnit Y)
    (hi : Injective (descend h)) : IsUnit w.1 ∨ IsUnit w.2 := by
  have h0 : (-Y,X) ∈ R ∙ w := by
    rw [← ker_mkQ (R ∙ w),LinearMap.mem_ker]
    apply hi
    rw [map_zero]
    change X*(-Y)+Y*X = 0
    ring
  obtain ⟨a,ha⟩ := mem_span_singleton.mp h0
  rcases hu with hx|hy
  · have e : a*w.2 = X := congrArg Prod.snd ha
    exact Or.inr (IsUnit.mul_iff.mp (e.symm ▸ hx : IsUnit (a*w.2))).2
  have e : a*w.1 = -Y := congrArg Prod.fst ha
  exact Or.inl (IsUnit.mul_iff.mp (e.symm ▸ hy.neg : IsUnit (a*w.1))).2

lemma sec_equiv {u v : R} (h : u*w.1+v*w.2 = 1) : Nonempty (Second w ≃ₗ[R] R) := by
  have h0 : (-w.2)*w.1 + w.1*w.2 = 0 := by ring
  refine ⟨LinearEquiv.ofBijective (descend h0) ⟨?_,?_⟩⟩
  · apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    obtain ⟨⟨a,b⟩,rfl⟩ := (R ∙ w).mkQ_surjective z
    change -w.2*a+w.1*b = 0 at hz
    rw [← LinearMap.mem_ker,ker_mkQ,mem_span_singleton]
    refine ⟨u*a+v*b,Prod.ext ?_ ?_⟩
    · change (u*a+v*b)*w.1 = a
      linear_combination a*h+v*hz
    change (u*a+v*b)*w.2 = b
    linear_combination b*h-u*hz
  intro a
  refine ⟨(R ∙ w).mkQ (-v*a,u*a),?_⟩
  change -w.2*(-v*a)+w.1*(u*a) = a
  linear_combination a*h

variable {n : ℕ} {D : M4 (Coeff n)} (B : Data D)

theorem second_size (x y : Vec (Coeff n)) :
    Nat.card (Coeff n) ≤ Nat.card (Second (value B x y)) ∧
      (Nat.card (Second (value B x y)) = Nat.card (Coeff n) →
       IsUnit (pair B 1 0 x y) ∨ IsUnit (pair B 0 1 x y)) := by
  obtain ⟨c,d,h,hu⟩ := chain_member B x y
  rw [linear] at h
  have h' : c*(value B x y).1 + d*(value B x y).2 = 0 := h
  have hs := onto h' hu
  exact ⟨Nat.card_le_card_of_surjective _ hs,fun hc =>
    primitive h' hu ((Nat.bijective_iff_surjective_and_card _).mpr ⟨hs,hc⟩).1⟩

end Gross.Minimum
