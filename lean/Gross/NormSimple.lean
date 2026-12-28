import Gross.NormLocal
import Gross.LayerTower

/-! Unit Pfaffians and the radical over a finite chain ring. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

lemma pf_contract (X Y : R) (T w : Vec R) :
    cross (-T i₃) (T i₂) (quad (-T i₁) (-T i₀) Y (-X)) (cross X Y T w) =
      pf X Y T • w := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [cross,pf,quad,i₀,i₁,i₂,i₃,Pi.smul_apply,smul_eq_mul] <;> ring

lemma cross_zero (X Y : R) (T : Vec R) : cross X Y T (0 : Vec R) = 0 := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [cross,quad]

lemma cross_regular (X Y : R) (T w : Vec R) (h : IsUnit (pf X Y T)) :
    cross X Y T w = 0 ↔ w = 0 := by
  constructor
  · intro hw
    have e := pf_contract X Y T w
    rw [hw,cross_zero] at e
    exact funext fun i => unit_zero h (congrFun e.symm i)
  · rintro rfl
    exact cross_zero _ _ _

variable (B : Data M)

lemma contract_scale (X Y r : R) (w : Vec R) :
    cross (r*X) (r*Y) (B.tail (r*X) (r*Y)) w = cross X Y (B.tail X Y) (r • w) := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [cross,quad,Data.tail_at,i₀,i₁,i₂,i₃,Pi.smul_apply,smul_eq_mul] <;> ring

lemma reverse_unit {ρ : ResidueMap R F} (h : Fits ρ false B) (c : R) :
    IsUnit (pf c 1 (B.tail c 1)) := by
  have e : pf c 1 (B.tail c 1) = B.constTerm*c^2 + B.middle*c + B.lead := by
    simp only [Data.lead,Data.constTerm,Data.middle,pf,Data.tail_at]
    ring
  apply ρ.lift
  obtain ⟨h₁,h₂,h₃⟩ := h.coefficients
  rw [e,map_add,map_add,map_mul,map_mul,map_pow,h₁,h₂,h₃]
  exact (by decide +kernel : ∀ x : F, 44*x^2+33*x+80 ≠ 0) _

lemma chain (n : ℕ) (x y : Coeff n) : x ∣ y ∨ y ∣ x := by
  obtain ⟨a,rfl⟩ := ZMod.ringHom_surjective (atLevel n) x
  obtain ⟨b,rfl⟩ := ZMod.ringHom_surjective (atLevel n) y
  exact (ValuationRing.dvd_total a b).imp (map_dvd _) (map_dvd _)

theorem unsplit {ρ : ResidueMap R F} (h : Fits ρ false B) (X Y : R)
    (hd : X ∣ Y ∨ Y ∣ X) (w : Vec R) :
    cross X Y (B.tail X Y) w = 0 ↔ X • w = 0 ∧ Y • w = 0 := by
  rcases hd with ⟨c,rfl⟩|⟨c,rfl⟩
  · have e := contract_scale B 1 c X w
    rw [mul_one] at e
    rw [e,cross_regular _ _ _ _ (h.absent c)]
    exact (and_iff_left_of_imp fun hx => by rw [mul_comm,MulAction.mul_smul,hx,smul_zero]).symm
  · have e := contract_scale B c 1 Y w
    rw [mul_one] at e
    rw [e,cross_regular _ _ _ _ (reverse_unit B h c)]
    exact (and_iff_right_of_imp fun hy => by rw [mul_comm,MulAction.mul_smul,hy,smul_zero]).symm

end Gross.Norm
