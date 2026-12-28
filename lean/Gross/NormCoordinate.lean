import Gross.NormForms

/-! Every alternating form has a unique ten-entry table, also in characteristic two. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
variable {R : Type} [CommRing R] {M : M4 R}

variable {A : Type} [AddCommGroup A] [Module R A]

def laws (f : A → A → R) : Prop :=
  (∀ w, f w w = 0) ∧ (∀ x y, f x y = -f y x) ∧
    ∀ w v x c, f w (c • v + x) = c * f w v + f w x

theorem table_laws (P : Coords R) : laws (applyForm P) :=
  ⟨form_alt P,form_skew P,form_right P⟩

def plusAxis : Point R := (1,0)
def axis (i : Four) : Point R := (0,single i)

lemma expand (w : Point R) :
    w.1 • (plusAxis : Point R) + (w.2 i₀ • axis i₀ + (w.2 i₁ • axis i₁ +
      (w.2 i₂ • axis i₂ + (w.2 i₃ • axis i₃ + 0)))) = w := by
  apply Prod.ext
  · simp [plusAxis,axis]
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;> simp [plusAxis,axis,single,i₀,i₁,i₂,i₃]

lemma at_zero {f : A → A → R} (h : laws f) (x : A) : f x 0 = 0 := by
  have e := h.2.2 x 0 0 1
  simpa using e

lemma determined {f g : Point R → Point R → R} (hf : laws f) (hg : laws g)
    {x y : Point R} (hp : f x plusAxis = g y plusAxis)
    (hm : ∀ i, f x (axis i) = g y (axis i)) (v : Point R) : f x v = g y v := by
  conv_lhs => arg 2; rw [← expand v]
  conv_rhs => arg 2; rw [← expand v]
  simp only [hf.2.2,hg.2.2,hp,hm,at_zero hf,at_zero hg]

def recover (f : Point R → Point R → R) : Coords R :=
  let g := fun i j => f (axis i) (axis j)
  (fun i => f plusAxis (axis i),g i₀ i₁,g i₀ i₂,quad (g i₀ i₃) (g i₁ i₂) (g i₁ i₃) (g i₂ i₃))

lemma at_plus (P : Coords R) (i : Four) : applyForm P plusAxis (axis i) = P.1 i := by
  rw [applyForm,plusAxis,axis,one_mul,zero_mul,sub_zero,dot_zero,add_zero,dot_comm,dot_single]

lemma at_pair (P : Coords R) (i j : Four) :
    applyForm P (axis i) (axis j) = cross P.2.1 P.2.2.1 P.2.2.2 (single j) i := by
  simp only [applyForm,axis,zero_mul,sub_zero,zero_add,dot_single]

lemma back (P : Coords R) : recover (applyForm P) = P := by
  rcases P with ⟨c,X,Y,T⟩
  simp [recover,at_plus,at_pair,cross,single,quad,i₀,i₁,i₂,i₃]
  exact quad_eq _

theorem reconstruct {f : Point R → Point R → R} (hf : laws f) :
    applyForm (recover f) = f := by
  have hg := table_laws (recover f)
  have plus (i) : applyForm (recover f) plusAxis (axis i) = f plusAxis (axis i) := by
    rw [at_plus]; rfl
  have e (i j) : applyForm (recover f) (axis i) (axis j) = f (axis i) (axis j) := by
    have h₁ (a) : f (axis a) (axis a) = 0 := hf.1 _
    have h₂ (a b) : -f (axis a) (axis b) = f (axis b) (axis a) := (hf.2.1 _ _).symm
    rw [at_pair]
    rcases i with ⟨a,b⟩
    rcases j with ⟨c,d⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [recover,cross,quad,single,i₀,i₁,i₂,i₃,h₁,h₂]
  have p (x) : applyForm (recover f) plusAxis x = f plusAxis x :=
    determined hg hf ((hg.1 _).trans (hf.1 _).symm) plus x
  have q (i x) : applyForm (recover f) (axis i) x = f (axis i) x :=
    determined hg hf (by rw [hg.2.1,plus,hf.2.1 (axis i)]) (e i) x
  funext x y
  apply determined hg hf _ _ y
  · rw [hg.2.1,p,hf.2.1 x]
  intro i
  rw [hg.2.1,q,hf.2.1 x]

end Gross.Norm
