import Gross.NormLocal
import Gross.LayerGraph

/-! The two decomposable members of the pencil give independent pairs of equations. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
variable {R : Type} [CommRing R] {M : M4 R}

variable (B : Data M)

def col (z : R) : Vec R := B.graph z 0

def block (z a b : R) : Vec R := a • col B z + b • B.second z

lemma block_eq (z a b : R) :
    block B z a b =
    quad a b (-a * B.tail 1 z i₁ + b * z) (-a * B.tail 1 z i₂ + b * B.tail 1 z i₀) := by
  funext i
  rcases i with ⟨u,v⟩
  cases u <;> cases v <;>
    simp only [block,col,Data.graph,Data.second,quad,i₀,i₁,i₂,Pi.add_apply,Pi.smul_apply,
      smul_eq_mul] <;> ring

lemma complement {z t : R} (hd : IsUnit (pf 0 1 B.D)) (hu : IsUnit (z-t))
    (a b c d : R) :
    block B z a b + block B t c d = 0 ↔ a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by
  rw [block_eq,block_eq]
  constructor
  · intro h
    have ha : a+c = 0 := congrFun h i₀
    have hb : b+d = 0 := congrFun h i₁
    have hc : c = -a := by linear_combination ha
    have he : d = -b := by linear_combination hb
    subst c d
    have h₂ := congrFun h i₂
    have h₃ := congrFun h i₃
    simp only [Pi.add_apply,Pi.zero_apply,quad,i₀,i₁,i₂,i₃,Data.tail_at] at h₂ h₃
    have h₄ : -a*B.D i₁ + b = 0 := by apply unit_zero hu; linear_combination h₂
    have h₅ : -a*B.D i₂ + b*B.D i₀ = 0 := by apply unit_zero hu; linear_combination h₃
    have h₆ : a = 0 := by
      apply unit_zero hd
      unfold pf
      linear_combination h₅ - B.D i₀ * h₄
    have h₇ : b = 0 := by simpa [h₆] using h₄
    simp [h₆,h₇]
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    funext i
    rcases i with ⟨u,v⟩
    cases u <;> cases v <;> simp [quad]

lemma elementary (x y v : Vec R) :
    cross (edge x y i₀ i₁) (edge x y i₀ i₂) (rest x y) v =
    dot y v • x + (-(dot x v)) • y := by
  funext i
  rcases i with ⟨a,b⟩
  cases a <;> cases b <;>
    simp only [cross,quad,rest,edge,dot,i₀,i₁,i₂,i₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    ring

lemma one_root {z : R} (h : B.pol z = 0) (v : Vec R) :
    cross 1 z (B.tail 1 z) v = block B z (dot (B.second z) v) (-dot (col B z) v) := by
  have e := elementary (col B z) (B.second z) v
  have h₁ : edge (col B z) (B.second z) i₀ i₁ = 1 := by
    change 1*1 - 0*0 = (1:R)
    ring
  have h₂ : edge (col B z) (B.second z) i₀ i₂ = z := by
    change 1*z - _*0 = z
    ring
  rw [(B.flat_iff (col B z) (B.second z)).mp (B.graph_flat z 0 h)] at e
  rw [h₁,h₂] at e
  exact e

lemma together (z t a b : R) (v : Vec R) :
    cross (a+b) (a*z+b*t) (B.tail (a+b) (a*z+b*t)) v =
    a • cross 1 z (B.tail 1 z) v + b • cross 1 t (B.tail 1 t) v := by
  funext i
  rcases i with ⟨u,w⟩
  cases u <;> cases w <;>
    simp only [cross,quad,Data.tail_at,i₀,i₁,i₂,i₃,Pi.add_apply,Pi.smul_apply,smul_eq_mul] <;>
    ring

def project (z : R) (v : Vec R) := (dot (col B z) v,dot (B.second z) v)

lemma block_scale (z a b c : R) : c • block B z a b = block B z (c*a) (c*b) := by
  simp only [block,smul_add,smul_smul]

theorem split_pair {z t : R} (hd : IsUnit (pf 0 1 B.D)) (hu : IsUnit (z-t))
    (hz : B.pol z = 0) (ht : B.pol t = 0) (a b : R) (v : Vec R) :
    cross (a+b) (a*z+b*t) (B.tail (a+b) (a*z+b*t)) v = 0 ↔
      a • project B z v = 0 ∧ b • project B t v = 0 := by
  rw [together,one_root _ hz,one_root _ ht,block_scale,block_scale,complement _ hd hu]
  simp only [project,Prod.smul_mk,Prod.mk_eq_zero,smul_eq_mul,mul_neg,neg_eq_zero]
  tauto

end Gross.Norm
