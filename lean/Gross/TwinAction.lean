import Gross.TwinSigns
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

/-! Work in the compositum of the images of all embeddings. An
automorphism induces the same permutation of the four real labels
in both actions, with possibly different signs. -/

noncomputable section
namespace Gross.Twin

open scoped Classical
open Function
set_option autoImplicit false
set_option maxHeartbeats 1100000

def N : IntermediateField ℚ Qp :=
  IntermediateField.adjoin ℚ {z : Qp | ∃ s j x, emb s j x = z}

def liftEmb (s : Bool) (j : Tag) : K s →ₐ[ℚ] N :=
  (emb s j).codRestrict N.toSubalgebra (fun x => IntermediateField.subset_adjoin ℚ _
    (show emb s j x ∈ {z : Qp | ∃ s j x, emb s j x = z} from ⟨s,j,x,rfl⟩))

def bigT (i : Four) : N := liftEmb false (i,true) (theta false)
def bigY (s : Bool) (i : Four) : N := liftEmb s (i,true) (gen s)

lemma coe_lift (s : Bool) (j : Tag) (x : K s) :
    (liftEmb s j x : Qp) = emb s j x := rfl

lemma coe_t (i : Four) : (bigT i : Qp) = tq i := emb_theta false (i,true)
lemma coe_y (s : Bool) (i : Four) : (bigY s i : Qp) = localY s i := emb_gen s (i,true)

lemma at_theta (s : Bool) (j : Tag) : liftEmb s j (theta s) = bigT j.1 := by
  apply Subtype.ext
  rw [coe_lift,emb_theta,coe_t]

lemma at_gen (s : Bool) (j : Tag) :
    liftEmb s j (gen s) = (epsilon j.2 : N)*bigY s j.1 := by
  rcases j with ⟨i,b⟩
  cases b
  · simp only [epsilon,Bool.false_eq_true,if_false,Int.cast_neg,Int.cast_one,neg_one_mul]
    apply Subtype.ext
    change (liftEmb s (i,false) (gen s) : Qp) = -(bigY s i : Qp)
    rw [coe_lift,emb_gen,coe_y]
    rfl
  · simp only [epsilon,if_true,Int.cast_one,one_mul]
    rfl

lemma valY (s : Bool) (i : Four) : N.val (bigY s i) = localY s i := coe_y s i

theorem expansion_N (i : Four) : ∑ k, (S k i:N)*bigY false k = bigY true i := by
  suffices he : N.val (∑ k, (S k i:N)*bigY false k) = N.val (bigY true i) from
    N.val.injective he
  simp only [map_sum,map_mul,map_intCast,valY]
  exact expansion i

abbrev Auto := N ≃ₐ[ℚ] N
variable (g : Auto)

def acted (s : Bool) (j : Tag) : K s →ₐ[ℚ] Qp :=
  N.val.comp (g.toAlgHom.comp (liftEmb s j))

def perm (s : Bool) (j : Tag) : Tag :=
  ((all_embeddings s).surjective (acted g s j)).choose

lemma perm_eq (s : Bool) (j : Tag) : emb s (perm g s j) = acted g s j :=
  ((all_embeddings s).surjective (acted g s j)).choose_spec

lemma perm_lift (s : Bool) (j : Tag) (x : K s) :
    liftEmb s (perm g s j) x = g (liftEmb s j x) := by
  apply Subtype.ext
  exact DFunLike.congr_fun (perm_eq g s j) x

theorem perm_bijective (s : Bool) : Bijective (perm g s) := by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  apply emb_inj
  apply AlgHom.ext
  intro x
  have he := perm_lift g s i x
  rw [e,perm_lift] at he
  exact congrArg Subtype.val (g.injective he.symm)

lemma bigT_inj : Injective bigT := by
  intro i j h
  exact t_injective (by rw [← coe_t,← coe_t,h])

def label (i : Four) : Four := (perm g false (i,true)).1

lemma label_act (i : Four) : bigT (label g i) = g (bigT i) := by
  have e := perm_lift g false (i,true) (theta false)
  rw [at_theta,at_theta] at e
  exact e

def order : Equiv.Perm Four := Equiv.ofBijective (label g) (by
  apply Finite.injective_iff_bijective.mp
  intro i j e
  apply bigT_inj
  apply g.injective
  rw [← label_act,← label_act,e])

lemma same_action (s : Bool) (j : Tag) : (perm g s j).1 = order g j.1 := by
  apply bigT_inj
  change bigT _ = bigT (label g _)
  rw [label_act]
  simpa only [at_theta] using perm_lift g s j (theta s)

def sign (s : Bool) (i : Four) := (perm g s (i,true)).2

lemma sign_act (s : Bool) (i : Four) :
    g (bigY s i) = (epsilon (sign g s i):N) * bigY s (order g i) := by
  rw [bigY,← perm_lift,at_gen,same_action]
  rfl

lemma sign_at (s : Bool) (i : Tag) :
    epsilon (perm g s i).2 = epsilon i.2 * epsilon (sign g s i.1) := by
  rcases i with ⟨k,b⟩
  change epsilon (perm g s (k,b)).2 = epsilon b * epsilon (perm g s (k,true)).2
  cases b
  · have h : (perm g s (k,false)).2 ≠ (perm g s (k,true)).2 := by
      intro he
      have hc := (perm_bijective g s).injective (Prod.ext (by rw [same_action,same_action]) he)
      exact Bool.false_ne_true (congrArg Prod.snd hc)
    revert h
    generalize (perm g s (k,false)).2 = a
    generalize (perm g s (k,true)).2 = b
    cases a <;> cases b <;> simp [epsilon]
  · simp [epsilon]

end Gross.Twin
