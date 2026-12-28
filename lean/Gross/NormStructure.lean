import Gross.NormDouble
import Gross.NormSimple
import Gross.LayerCount

/-! Elementary divisors of the local obstruction for every abelian quotient. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

def kill {V : Type} [AddCommGroup V] [Module R V] (N : Submodule R (Point R))
    (f : Vec R → V) : Submodule R R where
  carrier := {a | ∀ w ∈ N, a • f w.2 = 0}
  zero_mem' := fun w _ => zero_smul _ _
  add_mem' := fun {a b} ha hb w hw => by rw [add_smul,ha w hw,hb w hw,add_zero]
  smul_mem' := fun c a ha w hw => by rw [smul_eq_mul,MulAction.mul_smul,ha w hw,smul_zero]

lemma split_test {V W : Type} [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    (N : Submodule R (Point R)) (f : Vec R → V) (g : Vec R → W) (a b : R) :
    (∀ w ∈ N, a • f w.2 = 0 ∧ b • g w.2 = 0) ↔ a ∈ kill N f ∧ b ∈ kill N g :=
  ⟨fun h => ⟨fun w hw => (h w hw).1,fun w hw => (h w hw).2⟩,
    fun h w hw => ⟨h.1 w hw,h.2 w hw⟩⟩

variable (B : Data M) (N : Submodule R (Point R))

theorem diagonal (f : (R × R) →ₗ[R] (R × R)) (hf : Bijective f)
    (I J : Submodule R R)
    (h : ∀ x, coordinate B (f x) ∈ obstruction M N ↔ x.1 ∈ I ∧ x.2 ∈ J) :
    Nonempty ((↥I × ↥J) ≃ₗ[R] ↥(obstruction M N)) := by
  let j : (↥I × ↥J) →ₗ[R] R × R := I.subtype.prodMap J.subtype
  let g := ((coordinate B).comp f).comp j
  let u : (↥I × ↥J) →ₗ[R] ↥(obstruction M N) :=
    g.codRestrict _ fun x => (h (j x)).mpr ⟨x.1.2,x.2.2⟩
  refine ⟨LinearEquiv.ofBijective u ⟨?_,?_⟩⟩
  · intro x y e
    have h' : j x = j y := hf.1 (coordinate_inj B (congrArg Subtype.val e))
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  · rintro ⟨P,hp⟩
    obtain ⟨y,hy⟩ := hf.2 (P.2.1,P.2.2.1)
    have e : coordinate B (f y) = P := (congrArg (coordinate B) hy).trans
      ((mem_iff B N P).mp hp).1.symm
    have hm := (h y).mp (e.symm ▸ hp)
    exact ⟨(⟨y.1,hm.1⟩,⟨y.2,hm.2⟩),Subtype.ext e⟩

def two_forms (z t : R) : (R × R) →ₗ[R] R × R where
  toFun x := (x.1+x.2,x.1*z+x.2*t)
  map_add' a b := by simp only [Prod.fst_add,Prod.snd_add,Prod.mk_add_mk,Prod.mk.injEq]; constructor <;> ring
  map_smul' c a := by simp only [Prod.smul_fst,Prod.smul_snd,RingHom.id_apply,
    Prod.smul_mk,smul_eq_mul,Prod.mk.injEq]; constructor <;> ring

lemma change_coords {z t : R} (h : IsUnit (z-t)) : Bijective (two_forms z t) := by
  constructor
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    change (a+b,a*z+b*t) = (c+d,c*z+d*t) at e
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj e
    apply Prod.ext
    · apply uncancel h
      linear_combination h₂ - t * h₁
    · apply uncancel h
      linear_combination z * h₁ - h₂
  · rintro ⟨x,y⟩
    obtain ⟨a,ha⟩ := select_scalar (b := y-x*t) h
    refine ⟨(a,x-a),Prod.ext ?_ ?_⟩
    · change a+(x-a) = x
      ring
    · change a*z+(x-a)*t = y
      linear_combination -ha

theorem first_structure {n : ℕ} {M : M4 (Coeff n)} (D : Data M)
    (h : Fits (atPrime n) false D) (L : Submodule (Coeff n) (Point (Coeff n))) :
    Nonempty ((↥(kill L id) × ↥(kill L id)) ≃ₗ[Coeff n] ↥(obstruction M L)) := by
  apply diagonal D L LinearMap.id ⟨injective_id,surjective_id⟩
  rintro ⟨a,b⟩
  change pencil D a b ∈ obstruction M L ↔ _
  rw [pencil_mem]
  exact (forall_congr' fun w : Point (Coeff n) => forall_congr' fun _ =>
    unsplit D h a b (chain n a b) w.2).trans (split_test L id id a b)

variable {ρ : ResidueMap R F}

lemma distinct (r : ChartRoots ρ B) : IsUnit (r.z false - r.z true) := by
  apply ρ.lift
  rw [map_sub,r.residue,r.residue]
  exact (by decide +kernel : (↑(label false) : F) - ↑(label true) ≠ 0)

theorem second_structure (r : ChartRoots ρ B) :
    Nonempty ((↥(kill N (project B (r.z false))) × ↥(kill N (project B (r.z true))))
      ≃ₗ[R] ↥(obstruction M N)) := by
  apply diagonal B N _ (change_coords (distinct B r))
  rintro ⟨a,b⟩
  change pencil B (a+b) (a*r.z false + b*r.z true) ∈ obstruction M N ↔ _
  rw [pencil_mem]
  exact (forall_congr' fun w : Point R => forall_congr' fun _ =>
    split_pair B r.fit.leading (distinct B r) (r.root _) (r.root _) a b w.2).trans
      (split_test N _ _ a b)

end Gross.Norm
