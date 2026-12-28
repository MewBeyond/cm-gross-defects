import Gross.LayerExterior

/-! Alternating forms on the five coordinates of the Galois group. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
variable {R : Type} [CommRing R] {M : M4 R}

abbrev Coords (R : Type) := Vec R × R × R × Vec R

def dot (x y : Vec R) :=
  x i₀*y i₀ + x i₁*y i₁ + x i₂*y i₂ + x i₃*y i₃

def single (i : Four) : Vec R := fun j => if j = i then 1 else 0

def cross (X Y : R) (T x : Vec R) : Vec R :=
  quad ( X*x i₁ + Y*x i₂ + T i₀*x i₃)
       (-X*x i₀ + T i₁*x i₂ + T i₂*x i₃)
       (-Y*x i₀ - T i₁*x i₁ + T i₃*x i₃)
       (-T i₀*x i₀ - T i₂*x i₁ - T i₃*x i₂)

def applyForm (P : Coords R) (w v : Point R) :=
  w.1 * dot P.1 v.2 - v.1 * dot P.1 w.2 + dot w.2 (cross P.2.1 P.2.2.1 P.2.2.2 v.2)

lemma dot_single (i : Four) (v : Vec R) : dot (single i) v = v i := by
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [dot,single,i₀,i₁,i₂,i₃]

lemma dot_comm (x y : Vec R) : dot x y = dot y x := by unfold dot; ring

lemma dot_neg (x y : Vec R) : dot x (-y) = -dot x y := by
  simp only [dot,Pi.neg_apply]
  ring

lemma dot_zero (x : Vec R) : dot (0 : Vec R) x = 0 := by simp [dot]

lemma cross_neg (X Y : R) (T x : Vec R) : cross X Y T (-x) = -cross X Y T x := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [cross,quad,Pi.neg_apply,i₀,i₁,i₂,i₃] <;> ring

lemma form_alt (P : Coords R) (v : Point R) : applyForm P v v = 0 := by
  simp only [applyForm,dot,cross,quad,i₀,i₁,i₂,i₃]
  ring

lemma form_right (P : Coords R) (w v x : Point R) (c : R) :
    applyForm P w (c • v + x) = c * applyForm P w v + applyForm P w x := by
  simp only [applyForm,dot,cross,quad,i₀,i₁,i₂,i₃,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  ring

lemma form_skew (P : Coords R) (v w : Point R) :
    applyForm P v w = -applyForm P w v := by
  simp only [applyForm,dot,cross,quad,i₀,i₁,i₂,i₃]
  ring

lemma form_add (P Q : Coords R) (v w : Point R) :
    applyForm (P+Q) v w = applyForm P v w + applyForm Q v w := by
  simp only [applyForm,dot,cross,quad,i₀,i₁,i₂,i₃,Prod.fst_add,Prod.snd_add,Pi.add_apply]
  ring

lemma form_mul (P : Coords R) (v w : Point R) (c : R) :
    applyForm (c • P) v w = c * applyForm P v w := by
  simp only [applyForm,dot,cross,quad,i₀,i₁,i₂,i₃,
    Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul]
  ring

lemma form_zero (v w : Point R) : applyForm (0 : Coords R) v w = 0 := by
  simpa only [zero_smul,zero_mul] using form_mul (0 : Coords R) v w 0

def inertia (i : Four) (s : Bool) : Point R := (1,if s then single i else -single i)

def other (M : M4 R) (i : Four) (s : Bool) : Point R := (0,if s then M i else -M i)

def test (M : M4 R) (P : Coords R) : Prop :=
  ∀ i s, applyForm P (inertia i s) (other M i s) = 0

/-- These are the locally trivial forms which factor through the quotient by N. -/
def obstruction (M : M4 R) (N : Submodule R (Point R)) : Submodule R (Coords R) where
  carrier := {P | test M P ∧ ∀ w ∈ N, ∀ v, applyForm P v w = 0}
  add_mem' := by
    rintro P Q ⟨hp,hh⟩ ⟨hq,hk⟩
    exact ⟨fun i s => by rw [form_add,hp i s,hq i s,add_zero],
      fun w hw v => by rw [form_add,hh w hw,hk w hw,add_zero]⟩
  smul_mem' := by
    rintro c P ⟨hp,hh⟩
    exact ⟨fun i s => by rw [form_mul,hp i s,mul_zero],
      fun w hw v => by rw [form_mul,hh w hw,mul_zero]⟩
  zero_mem' := ⟨fun _ _ => form_zero _ _,fun _ _ _ => form_zero _ _⟩

end Gross.Norm
