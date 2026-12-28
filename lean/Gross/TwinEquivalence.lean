import Gross.TwinAction

/-! An integral intertwiner with inverse over Z[1/3]. We also compare
the permutation characters on every automorphism of the common field. -/

noncomputable section
namespace Gross.Twin

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

variable (g : Auto)

def translated (i k : Four) : ℤ :=
  let j := (order g).symm k
  epsilon (sign g true i) * S j i * epsilon (sign g false j)

lemma translate (i : Four) :
    (∑ k, (translated g i k : N)*bigY false k) = bigY true (order g i) := by
  rw [← Equiv.sum_comp (order g)]
  have h := congrArg g (expansion_N i)
  rw [map_sum,sign_act] at h
  have he : (epsilon (sign g true i):N) * (epsilon (sign g true i):N) = 1 := by
    cases sign g true i <;> simp [epsilon]
  calc
    _ = (epsilon (sign g true i):N) * ∑ j, g ((S j i : N) * bigY false j) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [translated,Equiv.symm_apply_apply,Int.cast_mul,map_mul,map_intCast,sign_act]
      ring
    _ = _ := by rw [h,← mul_assoc,he,one_mul]

theorem intertwine (i j : Four) :
    S (order g j) (order g i) = epsilon (sign g true i) * S j i * epsilon (sign g false j) := by
  have h : ∀ k, tiny (translated g i k) := by
    intro k
    unfold translated
    dsimp only
    generalize (order g).symm k = a
    rcases entries.2 a i with e|e|e <;>
      cases sign g true i <;> cases sign g false a <;> norm_num [tiny,epsilon,e]
  have hz : translated g i (order g i) = 0 := by simp [translated,entries.1]
  have he := congrArg N.val (translate g i)
  simp only [map_sum,map_mul,map_intCast,valY] at he
  have hu := recognize (translated g i) (order g i) hz h he (order g j)
  simpa only [translated,Equiv.symm_apply_apply] using hu.symm

def W (i j : Tag) : ℤ := if S i.1 j.1 = epsilon i.2 * epsilon j.2 then 1 else 0

def V (i j : Tag) : ℤ := W j i - if i.1 = j.1 then 1 else 0

theorem inverse_test :
    (∀ i j, (∑ k, W i k * V k j) = if i = j then 3 else 0) ∧
    (∀ i j, (∑ k, V i k * W k j) = if i = j then 3 else 0) := by
  decide +kernel

theorem natural (i j : Tag) :
    W (perm g false i) (perm g true j) = W i j := by
  have hn (b : Bool) : epsilon b ≠ 0 := by cases b <;> norm_num [epsilon]
  unfold W
  rw [same_action,same_action,intertwine,sign_at,sign_at]
  have he : (epsilon i.2 * epsilon (sign g false i.1)) *
      (epsilon j.2 * epsilon (sign g true j.1)) =
      epsilon (sign g true j.1) * (epsilon i.2 * epsilon j.2) * epsilon (sign g false i.1) := by ring
  simp only [he,mul_left_inj' (hn _),mul_right_inj' (hn _)]

def fixed (s : Bool) := Finset.univ.filter (fun j => acted g s j = emb s j)

lemma tr (s : Bool) : ((fixed g s).card : ℤ) =
    ∑ j, if perm g s j = j then (1:ℤ) else 0 := by
  have he (j : Tag) : acted g s j = emb s j ↔ perm g s j = j := by
    rw [← perm_eq,(emb_inj s).eq_iff]
  simp [fixed,he]

theorem equal_fixed : (fixed g false).card = (fixed g true).card := by
  have left (i : Tag) :
      (∑ j, W i j * V (perm g true j) i) = if perm g false i = i then 3 else 0 := by
    rw [← inverse_test.1]
    refine Fintype.sum_equiv (Equiv.ofBijective _ (perm_bijective g true)) _ _ ?_
    intro j
    change W i j * V (perm g true j) i = W (perm g false i) (perm g true j) * V (perm g true j) i
    rw [natural]
  have right (j : Tag) :
      (∑ i, W i j * V (perm g true j) i) = if perm g true j = j then 3 else 0 := by
    rw [← inverse_test.2]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  have he := Finset.sum_comm (f := fun i j => W i j * V (perm g true j) i)
    (s := Finset.univ) (t := Finset.univ)
  simp only [left,right] at he
  apply Int.ofNat_inj.mp
  apply mul_left_cancel₀ (by decide : (3:ℤ) ≠ 0)
  rw [tr,tr,Finset.mul_sum,Finset.mul_sum]
  simpa only [mul_ite,mul_one,mul_zero] using he

end Gross.Twin
