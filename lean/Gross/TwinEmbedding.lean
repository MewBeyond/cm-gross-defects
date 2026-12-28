import Gross.TwinField
import Gross.TwinRoots

/-! Interpret both local towers as embeddings of the explicitly
presented fields. Recover the common real generator before separating
the embeddings by reduction. -/

noncomputable section
namespace Gross.Twin

open Polynomial PadicInt Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

section
variable {E : Type} [Field E] [CharZero E]

def decode (s : Bool) (x : E) : E :=
  if s then (10101+5421*x^2+858*x^4+14*x^6)/1111 else -x^2

omit [CharZero E] in
lemma satisfies (s : Bool) (x u : E) (hu : quart u = 0) (hx : x^2 = -rad s u) :
    octic s x = 0 := by
  have he : ((x^2)^4 + 63*(x^2)^3 + 483*(x^2)^2 + 702*x^2 + 97) =
      x^8+63*x^6+483*x^4+702*x^2+97 := by ring
  have hf : ((x^2)^4 + 21*(x^2)^3 + 150*(x^2)^2 + 417*x^2 + 388) =
      x^8+21*x^6+150*x^4+417*x^2+388 := by ring
  unfold quart at hu
  cases s
  · change x^8+21*x^6+150*x^4+417*x^2+388 = 0
    rw [← hf,hx]
    simp only [rad,Bool.false_eq_true,if_false]
    linear_combination hu
  · change x^8+63*x^6+483*x^4+702*x^2+97 = 0
    rw [← he,hx]
    simp only [rad,if_true]
    linear_combination (16*u^8-816*u^7+18000*u^6-223656*u^5+1706096*u^4-
      8147436*u^3+23671668*u^2-38061762*u+25833391)*hu

lemma recover (s : Bool) (x u : E) (hu : quart u = 0) (hx : x^2 = -rad s u) :
    decode s x = u := by
  cases s
  · change -x^2 = _
    rw [hx]
    simp [rad]
  · simp only [decode,if_true]
    rw [div_eq_iff (by norm_num : (1111:E) ≠ 0)]
    rw [show x^4 = (x^2)^2 by ring,show x^6 = (x^2)^3 by ring,hx]
    simp only [rad,if_true]
    unfold quart at hu
    linear_combination (112*u^5-3696*u^4+48216*u^3-307704*u^2+946076*u-1091796)*hu

end

variable (s : Bool)

def gen : K s := AdjoinRoot.root (rational s)
def theta : K s := decode s (gen s)

lemma eval_g {E : Type} [Field E] [Algebra ℚ E] (x : E) :
    aeval x (rational s) = octic s x := by
  cases s <;> simp [rational,g,octic,map_ofNat]

lemma equation : octic s (gen s) = 0 := by
  rw [← eval_g,gen,AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]

def point (j : Tag) : Zp := if j.2 then y s j.1 else -y s j.1
def tq (i : Four) : Qp := t i
def root (j : Tag) : Qp := point s j

lemma t_relation (i : Four) : quart (tq i) = 0 := by
  have e := congrArg ((↑) : Zp → Qp) (quart_zero i)
  unfold quart at e
  push_cast at e
  exact e

lemma root_relation (j : Tag) : (root s j)^2 = -rad s (tq j.1) := by
  have hx : (point s j)^2 = -rad s (t j.1) := by
    unfold point
    split <;> simp [y_square]
  have e := congrArg ((↑) : Zp → Qp) hx
  cases s <;> simpa [rad,root,tq] using e

lemma root_eqn (j : Tag) : aeval (root s j) (rational s) = 0 := by
  rw [eval_g]
  exact satisfies s _ _ (t_relation _) (root_relation s j)

def emb (j : Tag) : K s →ₐ[ℚ] Qp :=
  AdjoinRoot.liftHom (rational s) _ (root_eqn s j)

@[simp] lemma emb_gen (j : Tag) : emb s j (gen s) = root s j :=
  AdjoinRoot.liftHom_root _ _

lemma image_theta {E : Type} [Field E] [CharZero E] (σ : K s →ₐ[ℚ] E) :
    σ (theta s) = decode s (σ (gen s)) := by
  cases s <;> simp [theta,decode,map_ofNat]

@[simp] lemma emb_theta (j : Tag) : emb s j (theta s) = tq j.1 := by
  rw [image_theta,emb_gen]
  exact recover s _ _ (t_relation _) (root_relation s j)

lemma theta_zero : quart (theta s) = 0 := by
  let j : Tag := ((false,false),true)
  apply (emb s j).injective
  simpa [quart,map_ofNat]
    using t_relation j.1

lemma gen_square : gen s ^ 2 = -rad s (theta s) := by
  let j : Tag := ((false,false),true)
  apply (emb s j).injective
  cases s
  · simpa [rad,map_ofNat] using root_relation false j
  · simpa [rad,map_ofNat] using root_relation true j

lemma gen_integral : IsIntegral ℤ (gen s) := by
  refine ⟨g s,monic s,?_⟩
  change aeval (gen s) (g s) = 0
  cases s
  · simpa [octic,g,map_ofNat] using equation false
  · simpa [octic,g,map_ofNat] using equation true

lemma theta_integral : IsIntegral ℤ (theta s) := by
  let f : ℤ[X] := X^4-C 21*X^3+C 150*X^2-C 417*X+C 388
  have h : f.Monic := by unfold f; monicity!
  refine ⟨f,h,?_⟩
  change aeval (theta s) f = 0
  simpa [f,quart,map_ofNat] using theta_zero s

def red (j : Tag) : ZMod 101 :=
  if j.2 then (y₀ s j.1 : ZMod 101) else -(y₀ s j.1 : ZMod 101)

lemma reduce_pt (j : Tag) : toZMod (point s j) = red s j := by
  unfold point red
  split <;> simp [reduce_y]

lemma distinct : ∀ (s : Bool) (i j : Tag), (t₀ i.1 : ZMod 101) = t₀ j.1 → red s i = red s j → i = j := by
  decide +kernel

lemma emb_inj : Injective (emb s) := by
  intro i j e
  have ht : tq i.1 = tq j.1 := by rw [← emb_theta s i,← emb_theta s j,e]
  have hy : root s i = root s j := by rw [← emb_gen s i,← emb_gen s j,e]
  apply distinct s i j
  · rw [← reduce_t,← reduce_t]
    exact congrArg toZMod (show t i.1 = t j.1 from Subtype.ext ht)
  · rw [← reduce_pt,← reduce_pt]
    exact congrArg toZMod (show point s i = point s j from Subtype.ext hy)

theorem all_embeddings : Bijective (emb s) := by
  apply (emb_inj s).bijective_of_nat_card_le
  apply (card_algHom_le_finrank ℚ (K s) Qp).trans
  rw [degree_eight,Nat.card_eq_fintype_card]
  decide

def bar : K s →ₐ[ℚ] K s := AdjoinRoot.liftHom (rational s) (-gen s) (by
  rw [eval_g]
  exact satisfies s _ _ (theta_zero s) (by rw [neg_sq,gen_square]))

lemma negative : bar s (gen s) = -gen s := AdjoinRoot.liftHom_root _ _

lemma swap (i : Four) (b : Bool) (x : K s) :
    emb s (i,b) (bar s x) = emb s (i,!b) x := by
  have h : (emb s (i,b)).comp (bar s) = emb s (i,!b) := by
    apply AdjoinRoot.algHom_ext
    change emb s (i,b) (bar s (gen s)) = emb s (i,!b) (gen s)
    rw [negative,map_neg,emb_gen,emb_gen]
    cases b <;> simp [root,point]
  exact DFunLike.congr_fun h x

end Gross.Twin
