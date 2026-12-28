import Gross.TripleThird

/-! Each inertia generator covers the entire two-coordinate commutator
quotient. The determinant witness works over every finite residue ring. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 12000
open Matrix Frame Function Layer
open scoped Twin

variable {R : Type} [CommRing R]

lemma onto_of_minor (f : Vec R →ₗ[R] R × R) (x y : Vec R)
    (h : IsUnit (area (f x) (f y))) : Surjective f := by
  intro z
  obtain ⟨c,hc⟩ := Layer.select_scalar (b := area z (f y)) h
  obtain ⟨d,hd⟩ := Layer.select_scalar (b := area (f x) z) h
  refine ⟨c • x + d • y,?_⟩
  rw [map_add,map_smul,map_smul]
  apply Prod.ext
  · apply uncancel h
    simp only [area,Prod.fst_add,Prod.smul_fst,smul_eq_mul] at hc hd ⊢
    linear_combination -(f x).1*hc - (f y).1*hd
  · apply uncancel h
    simp only [area,Prod.snd_add,Prod.smul_snd,smul_eq_mul] at hc hd ⊢
    linear_combination -(f x).2*hc - (f y).2*hd

def col₁ (i : Four) := if i = i₀ then i₁ else i₀

def col₂ (i : Four) := if i.1 then i₁ else i₂

def minorAt {M : M4 R} (B : Data M) (i : Four) (b : Bool) :=
  let f := detect B (Norm.inertia i b).2
  area (f (Norm.single (col₁ i))) (f (Norm.single (col₂ i)))

lemma numerical_minor (s : Bool) (i : Four) (b : Bool) :
    minorAt (basic s) i b ≠ 0 := by
  rcases i with ⟨j,k⟩
  cases s <;> cases j <;> cases k <;> cases b <;> decide +kernel

lemma red_basis (n : ℕ) (i : Four) :
    reduce n ∘ Norm.single i = Norm.single i := by
  funext j
  by_cases h : j = i <;> simp [Norm.single,h]

lemma red_generator (n : ℕ) (i : Four) (b : Bool) :
    reduce n ∘ (Norm.inertia i b).2 = (Norm.inertia i b).2 := by
  cases b
  · funext j
    change reduce n (-Norm.single i j) = -Norm.single i j
    rw [map_neg]
    exact congrArg Neg.neg (congrFun (red_basis n i) j)
  · exact red_basis n i

lemma inertia_surjective {n : ℕ} {s : Bool} {M : M4 (Coeff n)}
    (B : Data M) (h : Fits (atPrime n) s B) (i : Four) (b : Bool) :
    Surjective (detect B (Norm.inertia i b).2) := by
  apply onto_of_minor _ (Norm.single (col₁ i)) (Norm.single (col₂ i))
  change IsUnit (minorAt B i b)
  apply (atPrime n).lift
  change reduce n (minorAt B i b) ≠ 0
  have e : reduce n (minorAt B i b) = minorAt (basic s) i b := by
    change reduce n (pair B 1 0 _ _ * pair B 0 1 _ _ - pair B 0 1 _ _ * pair B 1 0 _ _) = _
    rw [map_sub,map_mul,map_mul]
    simp only [reduces_pair B h,red_basis,red_generator,map_one,map_zero]
    rfl
  rw [e]
  exact numerical_minor s i b

theorem inertia_all (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ D : Data M, ∀ n i b,
        Surjective (detect (D.map (atLevel n)) (Norm.inertia i b).2) := by
  obtain ⟨L,hd,he⟩ := Twin.lower s (LogLimit.normalized 101)
  obtain ⟨V,h⟩ := Data.exists_lift red s L hd
  exact ⟨L,he,V,fun n => inertia_surjective _ (h.change n)⟩

end Gross.Triple
