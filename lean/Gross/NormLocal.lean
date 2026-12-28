import Gross.NormForms

/-! Solving the eight local tests before imposing the radical condition. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
variable {R : Type} [CommRing R] {M : M4 R}

lemma signed (M : M4 R) (c : Vec R) (X Y : R) (T : Vec R) (i : Four) :
    (∀ s, applyForm (c,X,Y,T) (inertia i s) (other M i s) = 0) ↔
    (M *ᵥ c) i + cross X Y T (M i) i = 0 ∧
    -(M *ᵥ c) i + cross X Y T (M i) i = 0 := by
  have h : dot c (M i) = (M *ᵥ c) i := by rw [dot_comm,component]; rfl
  have g : dot (-single i) (-(cross X Y T (M i))) = cross X Y T (M i) i := by
    rw [dot_neg,dot_comm,dot_neg,dot_comm,dot_single,neg_neg]
  simp only [Bool.forall_bool,applyForm,inertia,other,Bool.false_eq_true,if_false,if_true,
    zero_mul,sub_zero,one_mul,cross_neg,g,dot_neg,h,dot_single]
  exact and_comm

lemma local_solve (M : M4 R) (X Y : R) (T : Vec R) :
    (∀ i, cross X Y T (M i) i = 0) ↔ lhs M *ᵥ T = rhs M X Y := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [component,lhs,Matrix.of_apply,cross,rhs,i₀,i₁,i₂,i₃,quad] <;>
    constructor <;> intro h <;> (first | linear_combination h | linear_combination -h)

variable (B : Data M)

lemma local_iff (c : Vec R) (X Y : R) (T : Vec R) :
    test M (c,X,Y,T) ↔ c = 0 ∧ T = B.tail X Y := by
  conv_rhs =>
    rhs
    rw [← (vec_injective B.solve).eq_iff]
  rw [B.solution,← local_solve]
  constructor
  · intro h
    have hh (i) := (signed M c X Y T i).mp (h i)
    constructor
    · apply vec_injective B.regular
      change M *ᵥ c = M *ᵥ (0 : Vec R)
      rw [mulVec_zero]
      funext i
      apply unit_zero B.two
      linear_combination (hh i).1 - (hh i).2
    · intro i
      apply unit_zero B.two
      linear_combination (hh i).1 + (hh i).2
  · rintro ⟨rfl,h⟩ i
    exact (signed M 0 X Y T i).mpr (by simp [h i])

lemma in_radical (X Y : R) (T : Vec R) (w : Point R) :
    (∀ v, applyForm (0,X,Y,T) v w = 0) ↔ cross X Y T w.2 = 0 := by
  constructor
  · intro h
    funext i
    simpa only [applyForm,dot_zero,dot_single,Pi.zero_apply,mul_zero,sub_zero,zero_add]
      using h (0,single i)
  · intro h v
    simp only [applyForm,dot_zero,h,mul_zero,sub_zero,zero_add]
    rw [dot_comm,dot_zero]

def pencil (X Y : R) : Coords R := (0,X,Y,B.tail X Y)

theorem mem_iff (N : Submodule R (Point R)) (P : Coords R) :
    P ∈ obstruction M N ↔
    P = pencil B P.2.1 P.2.2.1 ∧ ∀ w ∈ N, cross P.2.1 P.2.2.1 P.2.2.2 w.2 = 0 := by
  rcases P with ⟨c,X,Y,T⟩
  change (test M (c,X,Y,T) ∧ ∀ w ∈ N, ∀ v, applyForm (c,X,Y,T) v w = 0) ↔
    (c,X,Y,T) = (0,X,Y,B.tail X Y) ∧ ∀ w ∈ N, cross X Y T w.2 = 0
  rw [local_iff B]
  simp only [Prod.mk.injEq,true_and]
  refine and_congr_right fun e => ?_
  rw [e.1]
  exact forall_congr' fun w => forall_congr' fun _ => in_radical _ _ _ _

lemma pencil_mem (N : Submodule R (Point R)) (X Y : R) :
    pencil B X Y ∈ obstruction M N ↔ ∀ w ∈ N, cross X Y (B.tail X Y) w.2 = 0 :=
  (mem_iff B N _).trans (and_iff_right rfl)

def coordinate : (R × R) →ₗ[R] Coords R where
  toFun t := pencil B t.1 t.2
  map_add' a b := by
    simp only [pencil,Data.tail,Prod.fst_add,Prod.snd_add,add_smul,Prod.mk_add_mk,zero_add]
    rw [add_add_add_comm]
  map_smul' c a := by
    simp only [pencil,Data.tail,Prod.smul_fst,Prod.smul_snd,Prod.smul_mk,smul_zero,
      smul_add,smul_smul,RingHom.id_apply,smul_eq_mul]

lemma coordinate_inj : Injective (coordinate B) := fun _ _ h =>
  Prod.ext (congrArg (fun t : Coords R => t.2.1) h)
    (congrArg (fun t : Coords R => t.2.2.1) h)

end Gross.Norm
