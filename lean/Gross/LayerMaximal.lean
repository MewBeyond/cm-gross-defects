import Gross.LayerGraph

/-! The unit-pivot locus has a canonical representative with
coordinate 0 equal to one. No point can be counted in both planes. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R : Type} [CommRing R] {M : M4 R} (B : Data M)

include B in
theorem Data.no_plus {x y : Point R} (h : y ∈ localSpace M x) (hp : pivot x y = 1) :
    x.1 = 0 ∧ y.1 = 0 := by
  have e := (equations B.regular B.two h).1
  change x.2 i₀*y.2 i₁-x.2 i₁*y.2 i₀ = 1 at hp
  constructor
  · linear_combination -x.1*hp + x.2 i₀*e i₁ - x.2 i₁*e i₀
  · linear_combination -y.1*hp - y.2 i₁*e i₀ + y.2 i₀*e i₁

lemma divides_minor {x y : Point R} (h : y ∈ localSpace M x)
    (ha : x.1 = 0) (hb : y.1 = 0) (i j : Four) :
    x.2 i ∣ edge x.2 y.2 i j ∧ x.2 j ∣ edge x.2 y.2 i j := by
  have he (k : Four) : ∃ c : R, y.2 k = c*x.2 k := by
    obtain ⟨c,hc⟩ := h k true
    rw [at_pos,at_pos,ha,hb,zero_add,zero_add] at hc
    exact ⟨c,congrArg Prod.fst hc⟩
  obtain ⟨a,h₁⟩ := he i
  obtain ⟨b,h₂⟩ := he j
  constructor
  · exact ⟨y.2 j - x.2 j * a,by rw [edge,h₁]; ring⟩
  · exact ⟨x.2 i * b - y.2 i,by rw [edge,h₂]; ring⟩

include B in
theorem Data.pivot_unit {x : Point R} (h : Maximal M x) : IsUnit (x.2 i₀) := by
  obtain ⟨y,hy,hp⟩ := h
  obtain ⟨ha,hb⟩ := B.no_plus hy hp
  exact isUnit_of_dvd_one ((divides_minor hy ha hb i₀ i₁).1.trans (dvd_of_eq hp))

def Data.RootUnits : Prop := ∀ z, B.pol z = 0 → IsUnit z ∧ IsUnit (B.tail 1 z i₀)

lemma Data.describe (h : B.RootUnits) {x : Point R} (hx : Maximal M x)
    (h₀ : x.2 i₀ = 1) : ∃ z t, B.Allowed z t ∧ x = (0,B.graph z t) := by
  obtain ⟨y,hy,hp⟩ := hx
  obtain ⟨ha,hb⟩ := B.no_plus hy hp
  have f : Flat M x.2 y.2 := (equations B.regular B.two hy).2
  let z := edge x.2 y.2 i₀ i₂
  obtain ⟨he,hz⟩ := B.normalize f hp
  have eg := B.graph_of f h₀ hp
  refine ⟨z,x.2 i₁,⟨hz,?_⟩,Prod.ext ha eg⟩
  change x.2 = B.graph z (x.2 i₁) at eg
  rw [← eg]
  obtain ⟨h₂,h₃⟩ := h z hz
  apply all_four
  · rw [h₀]
    exact isUnit_one
  · exact isUnit_of_dvd_one ((divides_minor hy ha hb i₀ i₁).2.trans (dvd_of_eq hp))
  · exact isUnit_of_dvd_unit (divides_minor hy ha hb i₀ i₂).2 h₂
  · have ht : edge x.2 y.2 i₀ i₃ = B.tail 1 z i₀ := congrFun he i₀
    exact isUnit_of_dvd_unit ((divides_minor hy ha hb i₀ i₃).2.trans (dvd_of_eq ht)) h₃

lemma Data.separate {k : Type} [CommRing k] [Nontrivial k]
    (ρ : ResidueMap R k) (hd : IsUnit (pf 0 1 B.D))
    {z z' t t' : R} (h : B.Allowed z t) (h' : B.Allowed z' t')
    (he : B.graph z t = B.graph z' t') : z = z' := by
  let x : Point R := (0,B.graph z t)
  let y : Point R := (0,B.second z)
  let w : Point R := (0,B.second z')
  have hx : Primitive x := Or.inr ⟨i₀,h.2 i₀⟩
  have hy : y ∈ localSpace M x := local_unit (B.graph_flat z t h.1) h.2
  have hw : w ∈ localSpace M x := by
    change _ ∈ localSpace M (0,B.graph z t)
    rw [he]
    exact local_unit (B.graph_flat z' t' h'.1) h'.2
  have hm := (localSpace M x).sub_mem hy hw
  have h₀ : pivot x (y-w) = 0 := by
    rw [map_sub]
    exact sub_self _
  obtain ⟨c,hc⟩ := (pivot_kernel ρ B hd hx hm).mp h₀
  have ha : 0-0 = c*1 := congrArg (fun a : Point R => a.2 i₀) hc
  have hb : z-z' = c * (B.graph z t i₂) := congrArg (fun a : Point R => a.2 i₂) hc
  rw [mul_one,sub_self] at ha
  rw [← ha,zero_mul] at hb
  exact sub_eq_zero.mp hb

abbrev Hits (M : M4 R) := {x : Point R // x.2 i₀ = 1 ∧ Maximal M x}

end Gross.Layer
