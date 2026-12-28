import Gross.MinJacobi
import Gross.TripleSingular

/-! Singular residue forms supply nonzero functionals that survive all three sets of relations. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin

lemma minus_character {D : M4 F} (B : Data D) {z : F} (hz : B.pol z = 0)
    (x y : Vec F) (h : pair B 1 z x y = 0) :
    ∃ η : Dual F (Vec F), Surjective η ∧ η x = 0 ∧ η y = 0 ∧ Equation B 1 z η := by
  obtain ⟨χ,hs,hx,hy,hχ⟩ := singular B hz x y h
  have hp : χ (1,0) = 0 := by
    have e := hχ (1,0) (0,Norm.single i₀) (0,Norm.single i₁)
    simp only [on_minus,formula,Norm.dot_zero,Norm.dot_single] at e
    simpa [Norm.cross,Norm.single,quad,i₀,i₁,i₂,i₃] using e
  let η := χ.comp (LinearMap.inr F F (Vec F))
  refine ⟨η,?_,hx,hy,fun u v w => ?_⟩
  · intro a
    obtain ⟨⟨b,v⟩,he⟩ := hs a
    have e : b • ((1,0) : Point F) + (0,v) = (b,v) := by simp
    rw [← e,map_add,map_smul,hp,smul_zero,zero_add] at he
    exact ⟨v,he⟩
  have e := hχ (0,u) (0,v) (0,w)
  simp only [on_minus] at e
  exact e

variable (n : ℕ)

def low (v : Double (Coeff n)) : Double F := (reduce n ∘ v.1,reduce n ∘ v.2)

def probe (n : ℕ) (z : F) (η : Dual F (Vec F)) (w : Double (Coeff n)) : F :=
  η (low n w).1 + z * η (low n w).2

variable (z : F) (η : Dual F (Vec F))

lemma probe_add (u v : Double (Coeff n)) :
    probe n z η (u+v) = probe n z η u + probe n z η v := by
  have e : low n (u+v) = low n u + low n v := by
    apply Prod.ext <;> funext i <;> exact map_add (reduce n) _ _
  unfold probe
  rw [e]
  simp only [Prod.fst_add,Prod.snd_add,map_add]
  ring

lemma probe_smul (a : Coeff n) (u : Double (Coeff n)) :
    probe n z η (a • u) = reduce n a * probe n z η u := by
  have e : low n (a • u) = reduce n a • low n u := by
    apply Prod.ext <;> funext i <;> exact map_mul (reduce n) _ _
  unfold probe
  rw [e]
  change η (reduce n a • (low n u).1) + z * η (reduce n a • (low n u).2) = _
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  ring

lemma probe_sub (u v : Double (Coeff n)) :
    probe n z η (u-v) = probe n z η u - probe n z η v := by
  rw [sub_eq_add_neg,← neg_one_smul (Coeff n) v,probe_add,probe_smul,map_neg,map_one]
  ring

lemma probe_tensor (t : Coeff n × Coeff n) (u : Vec (Coeff n)) :
    probe n z η (purePair t u) = η (reduce n ∘ u) * (reduce n t.1 + z * reduce n t.2) := by
  have e : low n (purePair t u) =
      (reduce n t.1 • (reduce n ∘ u),reduce n t.2 • (reduce n ∘ u)) := by
    apply Prod.ext <;> funext i <;> exact map_mul (reduce n) _ _
  unfold probe
  rw [e]
  simp only [map_smul,smul_eq_mul]
  ring

def testKernel : Submodule (Coeff n) (Double (Coeff n)) where
  carrier := {v | probe n z η v = 0}
  zero_mem' := by
    have h := probe_smul n z η 0 0
    simpa using h
  add_mem' := fun {u v} hu hv => (probe_add n z η u v).trans
    (show probe n z η u + probe n z η v = 0 by rw [hu,hv,zero_add])
  smul_mem' := fun c x h => (probe_smul n z η c x).trans
    (show reduce n c * probe n z η x = 0 by rw [h,mul_zero])

end Gross.Minimum
