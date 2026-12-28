import Gross.GlobalValues
import Gross.ExactImage

/-! Necessary global relations on integral divisors of powers of p.
The argument uses neither sufficiency in the character sequence nor
a supplied value of the rank of the regulator. -/

noncomputable section
namespace Gross.OcticField

open OcticData PadicInt Residue Polynomial ImageTest
set_option autoImplicit false

def conjugate : FieldK →ₐ[ℚ] FieldK := AdjoinRoot.liftHom rational (-α) (by
  rw [aeval_octic]
  have h := equation
  unfold Residue.octic at *
  linear_combination h)

lemma negative : conjugate α = -α := AdjoinRoot.liftHom_root _ _

theorem involution (x : FieldK) : conjugate (conjugate x) = x := by
  have he : conjugate.comp conjugate = AlgHom.id ℚ FieldK := by
    apply AdjoinRoot.algHom_ext
    change conjugate (conjugate α) = α
    rw [negative,map_neg,negative,neg_neg]
  exact DFunLike.congr_fun he x

def Supported (p : ℕ) (x : FieldK) : Prop :=
  IsIntegral ℤ x ∧ ∃ (n : ℕ) (y : FieldK), IsIntegral ℤ y ∧ x * y = (p : FieldK)^n

lemma Supported.conj {p : ℕ} {x : FieldK} (h : Supported p x) :
    Supported p (conjugate x) := by
  obtain ⟨hx,n,y,hy,he⟩ := h
  exact ⟨hx.map conjugate,n,conjugate y,hy.map conjugate,by rw [← map_mul,he,map_pow,map_natCast]⟩

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d)

lemma opposite (i : Four) (b : Bool) (x : FieldK) :
    embedding h (i,b) (conjugate x) = embedding h (i,!b) x := by
  have he : (embedding h (i,b)).comp conjugate = embedding h (i,!b) := by
    apply AdjoinRoot.algHom_ext
    change embedding h (i,b) (conjugate α) = embedding h (i,!b) α
    rw [negative,map_neg,image_root,image_root]
    cases b <;> simp [localRoot]
  exact DFunLike.congr_fun he x

lemma ordinary_fixed (i : Fin 3) : conjugate (ordinary i) = ordinary i := by
  simp [ordinary,negative]

def Orders (x : FieldK) (v : Label → ℕ) : Prop :=
  ∀ j, ∃ u : ℤ_[p], IsUnit u ∧ embedding h j x = (p:ℚ_[p])^(v j) * u

lemma opposite_orders {x : FieldK} {v : Label → ℕ} (hv : Orders h x v) :
    Orders h (conjugate x) (fun j => v (j.1,!j.2)) := by
  rintro ⟨i,b⟩
  rw [opposite]
  exact hv (i,!b)

lemma ordinary_orders (v : Verified p d) (i : Fin 3) : Orders h (ordinary i) 0 := by
  rintro ⟨j,b⟩
  have hq := precision h (points_spec h) j
  obtain ⟨u,hu,he,_⟩ := unit_part (hq.step hq (constant i)) (v.1 i j)
  have hi : embedding h (j,true) (ordinary i) = (u:ℚ_[p]) := by
    rw [image_ordinary,he,pow_zero,one_mul]
  refine ⟨u,hu,?_⟩
  simp only [Pi.zero_apply,pow_zero,one_mul]
  cases b
  · have hf := opposite h j true (ordinary i)
    rw [ordinary_fixed,hi] at hf
    exact hf.symm
  · exact hi

variable (L : Normalized p)

def logSum (x : FieldK) (c : Tuple Four ℚ_[p]) : ℚ_[p] :=
  ∑ j, (logAt h L x (j,true)*(c (j,true)).1 + logAt h L x (j,false)*(c (j,false)).1)

def orderSum (v : Label → ℕ) (c : Tuple Four ℚ_[p]) : ℚ_[p] :=
  ∑ j : Four, ((v (j,true) : ℚ_[p])*(c (j,true)).2 + (v (j,false) : ℚ_[p])*(c (j,false)).2)

/-- Necessary principal idele equations in the basis consisting of
the negative scaled logarithm and the valuation. -/
def Principal (c : Tuple Four ℚ_[p]) : Prop :=
  ∀ (x : FieldK) (v : Label → ℕ), Supported p x → Orders h x v → logSum h L x c = orderSum v c

variable {c : Tuple Four ℚ_[p]}

lemma ordinary_equations (v : Verified p d) (r : Principal h L c) :
    (plusMatrix h L).mulVecLin (total c) = 0 := by
  funext i
  obtain ⟨hx,y,hy,he⟩ := ordinary_unit i
  have hs : Supported p (ordinary i) := ⟨hx,0,y,hy,by rwa [pow_zero]⟩
  have hm := r _ _ hs (ordinary_orders h v i)
  have hc (j : Four) : logAt h L (ordinary i) (j,false) = logAt h L (ordinary i) (j,true) := by
    have hh := opposite h j true (ordinary i)
    rw [ordinary_fixed] at hh
    unfold logAt
    rw [hh]
    rfl
  change (∑ j, logAt h L (ordinary i) (j,true) * total c j) = 0
  simpa [logSum,orderSum,hc,total,mul_add] using hm

def selected (i : Four) (e : ℕ) (j : Label) : ℕ := if (i,true) = j then e else 0

theorem generator_equations (v : Verified p d) (hd : Divisors p d) (r : Principal h L c)
    (i : Four) :
    let a := gen d i
    logSum h L (element a.g) c = a.h * (c (i,true)).2 ∧
    logSum h L (conjugate (element a.g)) c = a.h * (c (i,false)).2 := by
  let a := gen d i
  obtain ⟨_,hi,hf,he⟩ := global_product hd i
  have hs : Supported p (element a.g) := ⟨hi,a.h,_,hf,he⟩
  have ho : Orders h (element a.g) (selected i a.h) := valuations h v i
  constructor
  · rw [r _ _ hs ho]
    simp [orderSum,selected,ite_mul,a]
  · rw [r _ _ hs.conj (opposite_orders h ho)]
    simp [orderSum,selected,ite_mul,a]

end Gross.OcticField
