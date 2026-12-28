import Gross.LayerGraph

/-! Transport of the four equations. The same identities apply
to the p-adic integers and all their finite quotients. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) {M : M4 R}

lemma image_lhs (P : M4 R) : f.mapMatrix (lhs P) = lhs (f.mapMatrix P) := by
  ext ⟨i,j⟩ ⟨b,c⟩
  cases i <;> cases j <;> cases b <;> cases c <;>
    simp [lhs,quad,RingHom.mapMatrix_apply]

lemma image_rhs (P : M4 R) (X Y : R) :
    f ∘ rhs P X Y = rhs (f.mapMatrix P) (f X) (f Y) := by
  funext i
  rcases i with ⟨b,c⟩
  cases b <;> cases c <;> simp [rhs,quad,RingHom.mapMatrix_apply]

lemma image_eq {P : M4 R} {X Y : R} {T : Vec R} (h : lhs P *ᵥ T = rhs P X Y) :
    lhs (f.mapMatrix P) *ᵥ (f ∘ T) = rhs (f.mapMatrix P) (f X) (f Y) := by
  rw [← image_rhs,← h,← image_lhs]
  funext i
  simp [component,RingHom.mapMatrix_apply]

def Data.map (B : Data M) : Data (f.mapMatrix M) where
  regular := B.regular.map f.mapMatrix
  two := by simpa only [map_ofNat] using B.two.map f
  solve := by rw [← image_lhs]; exact B.solve.map f.mapMatrix
  A := f ∘ B.A
  D := f ∘ B.D
  atA := by simpa only [map_one,map_zero] using image_eq f B.atA
  atD := by simpa only [map_one,map_zero] using image_eq f B.atD

lemma map_pol (B : Data M) (z : R) : f (B.pol z) = (B.map f).pol (f z) := by
  simp [Data.pol,pf,Data.tail_at,Data.map]

lemma map_tail (B : Data M) (z : R) (i : Four) :
    f (B.tail 1 z i) = (B.map f).tail 1 (f z) i := by
  simp [Data.tail_at,Data.map]

lemma map_graph (B : Data M) (z t : R) (i : Four) :
    f (B.graph z t i) = (B.map f).graph (f z) (f t) i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [Data.graph,quad,map_tail]

lemma pf_map (X Y : R) (T : Vec R) :
    f (pf X Y T) = pf (f X) (f Y) (f ∘ T) := by simp [pf]

lemma solve_eq (P : M4 R) (hu : IsUnit (lhs P)) (X Y : R) :
    ∃ t, lhs P *ᵥ t = rhs P X Y := by
  obtain ⟨u,e⟩ := hu
  exact ⟨(↑u⁻¹ : M4 R) *ᵥ rhs P X Y,
    by rw [← e,Matrix.mulVec_mulVec,Units.mul_inv,one_mulVec]⟩

variable [Nontrivial S] (ρ : ResidueMap R S)

lemma lift_matrix {P : M4 R} (h : IsUnit (ρ.hom.mapMatrix P)) : IsUnit P := by
  rw [Matrix.isUnit_iff_isUnit_det,← RingHom.map_det] at h
  exact (Matrix.isUnit_iff_isUnit_det _).mpr (ρ.lift h.ne_zero)

lemma lift_data (P : M4 R) (h : Data (ρ.hom.mapMatrix P)) : Nonempty (Data P) := by
  have hm := lift_matrix ρ h.regular
  have h2 : IsUnit (2:R) := ρ.lift (by rw [map_ofNat]; exact h.two.ne_zero)
  have hs : IsUnit (lhs P) := lift_matrix ρ (by rw [image_lhs]; exact h.solve)
  obtain ⟨a,ha⟩ := solve_eq P hs 1 0
  obtain ⟨d,hd⟩ := solve_eq P hs 0 1
  exact ⟨⟨hm,h2,hs,a,d,ha,hd⟩⟩

lemma agree_A (B C : Data M) : B.A = C.A :=
  vec_injective B.solve (B.atA.trans C.atA.symm)

lemma agree_D (B C : Data M) : B.D = C.D :=
  vec_injective B.solve (B.atD.trans C.atD.symm)

end Gross.Layer
