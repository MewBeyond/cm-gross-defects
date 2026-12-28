import Gross.LayerPfaffian

/-! A single minor gives an injection of the dual into the coefficient ring.
We never cancel a nonunit in the Pfaffian equation. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R k : Type} [CommRing R] [CommRing k] [Nontrivial k] {M : M4 R}
variable (ρ : ResidueMap R k) (B : Data M)

lemma select_scalar {a b : R} (ha : IsUnit a) : ∃ c : R, b = c*a := by
  obtain ⟨u,rfl⟩ := ha
  exact ⟨b * (↑u⁻¹:R),by rw [mul_assoc,Units.inv_mul, mul_one]⟩

lemma first_unit {x y : Point R} (h : ∀ i, x.1*y.2 i = y.1*x.2 i) (ha : IsUnit x.1) :
    ∃ c : R, y = c • x := by
  obtain ⟨c,hc⟩ := select_scalar (b := y.1) ha
  refine ⟨c,Prod.ext hc (funext fun i => uncancel ha ?_)⟩
  change x.1*y.2 i = x.1*(c*x.2 i)
  rw [h,hc]
  ring

lemma minors_zero {x y : Vec R} (e : edge x y i₀ i₁ = 0)
    (h : edge x y i₀ i₂ = 0) (g : rest x y = 0) : ∀ i j, edge x y i j = 0 := by
  have q : edge x y i₀ i₃ = 0 := congrFun g i₀
  have r : edge x y i₁ i₂ = 0 := congrFun g i₁
  have s : edge x y i₁ i₃ = 0 := congrFun g i₂
  have t : edge x y i₂ i₃ = 0 := congrFun g i₃
  have hw (i j) (he : edge x y i j = 0) : edge x y j i = 0 := by
    unfold edge at *
    linear_combination -he
  have z (i) : edge x y i i = 0 := sub_self _
  exact all_four (all_four (z _) e h q) (all_four (hw _ _ e) (z _) r s)
    (all_four (hw _ _ h) (hw _ _ r) (z _) t)
    (all_four (hw _ _ q) (hw _ _ s) (hw _ _ t) (z _))

lemma collinear {x y : Point R} (h : ∀ i, x.1*y.2 i = y.1*x.2 i)
    (hx : ∃ i, IsUnit (x.2 i)) (he : ∀ i j, edge x.2 y.2 i j = 0) :
    ∃ c : R, y = c • x := by
  obtain ⟨i,hi⟩ := hx
  obtain ⟨c,hc⟩ := select_scalar (b := y.2 i) hi
  refine ⟨c,Prod.ext (uncancel hi ?_) (funext fun j => uncancel hi ?_)⟩
  · change x.2 i*y.1 = x.2 i*(c*x.1)
    have ha := h i
    rw [hc] at ha
    linear_combination -ha
  · change x.2 i*y.2 j = x.2 i*(c*x.2 j)
    have ha := sub_eq_zero.mp (he i j)
    rw [hc] at ha
    linear_combination ha

include ρ B in
theorem pivot_kernel (hd : IsUnit (pf 0 1 B.D)) {x y : Point R}
    (hx : Primitive x) (hy : y ∈ localSpace M x) :
    pivot x y = 0 ↔ ∃ c : R, y = c • x := by
  constructor
  · intro hp
    obtain ⟨h,f⟩ := equations B.regular B.two hy
    rcases hx with ha|hx
    · exact first_unit h ha
    apply collinear h hx
    change edge x.2 y.2 i₀ i₁ = 0 at hp
    obtain ⟨c,hc⟩ := B.ratio ρ hd hx f
    rw [hp,mul_zero] at hc
    apply minors_zero hp hc
    rw [(B.flat_iff _ _).mp f,hp,hc,Data.tail,zero_smul,zero_smul,zero_add]
  · rintro ⟨c,rfl⟩
    rw [map_smul,show pivot x x = 0 from sub_eq_zero.mpr (mul_comm _ _),smul_zero]

include ρ B in
theorem no_slope (hd : IsUnit (pf 0 1 B.D)) (hu : ∀ c, IsUnit (B.pol c))
    {x y : Point R} (hx : Primitive x) (hy : y ∈ localSpace M x) :
    ∃ c : R, y = c • x := by
  obtain ⟨h,f⟩ := equations B.regular B.two hy
  rcases hx with ha|hx
  · exact first_unit h ha
  apply (pivot_kernel ρ B hd (Or.inr hx) hy).mp
  obtain ⟨c,hc⟩ := B.ratio ρ hd hx f
  obtain ⟨i,hi⟩ := triple_unit ρ hx (show IsUnit (pf 1 c (B.tail 1 c)) from hu c)
  have he := congrFun (B.scaled f c hc) i
  rw [Pi.smul_apply,smul_eq_mul,Pi.zero_apply,mul_comm] at he
  exact unit_zero hi he

end Gross.Layer
