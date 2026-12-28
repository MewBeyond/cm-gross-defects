import Gross.TwinCompare
import Gross.TwinFrames

/-! Recovery of the full signed model from all principal relations.
The only finite rank test used to bound the dimension is the ordinary
unit minor. -/

noncomputable section
namespace Gross.Twin

open Module Frame
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1300000

abbrev Dir := Qp × (Four → Qp)

variable (s : Bool) (L : Normalized 101)

def columns (d : Dir) (i : Tag) : Qp × Qp := signed (R s L).mulVecLin i d

lemma columns_inj : Function.Injective (columns s L) := by
  intro u v h
  obtain ⟨a,x⟩ := u
  obtain ⟨b,y⟩ := v
  have hp (i : Four) : a+x i = b+y i := congrArg Prod.fst (congrFun h (i,true))
  have hn (i : Four) : a-x i = b-y i := congrArg Prod.fst (congrFun h (i,false))
  have he : a = b := by
    linear_combination ((hp (false,false)) + (hn (false,false)))/2
  refine Prod.ext he (funext fun i => ?_)
  exact add_left_cancel (he ▸ hp i : b+x i = b+y i)

def good (c : Tuple Four Qp) := ∀ x : K s, PUnit s x → test s L c x = 0

theorem constant_good (a : Qp) : good s L (fun _ => (a,0)) := by
  intro x hx
  rw [test_formula _ _ _ hx.nz]
  simp [← Finset.sum_mul,total_zero L hx]

lemma test_orders (c : Tuple Four Qp) (i : Tag) :
    test s L c (primary s i) =
    (pi s i.1).h*(c i).2 - ∑ j, lg s L (primary s i) j*(c j).1 := by
  rw [test_formula _ _ _ (primary_supported s i).unit.nz]
  simp [primary_order,ite_mul]

lemma primary_positive (v : Four → Qp) (i : Four) :
    (∑ j, lg s L (produce s (pi s i)) j * (columns s L (0,v) j).1) =
      (pi s i).h * ((R s L).mulVecLin v i) := by
  have hn : ((pi s i).h:Qp) ≠ 0 := Nat.cast_ne_zero.mpr (gen_products s i).2.2.ne'
  change _ = (pi s i).h * ∑ j, R s L i j * v j
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_bool,columns,plus_apply,minus_apply,zero_add,zero_sub,R,Matrix.of_apply]
  rw [← mul_assoc ((pi s i).h:Qp),mul_div_cancel₀ _ hn]
  ring

lemma primary_zero (v : Four → Qp) (i : Tag) :
    test s L (columns s L (0,v)) (primary s i) = 0 := by
  rw [test_orders]
  obtain ⟨i,b⟩ := i
  cases b
  · have he :
        (∑ j, lg s L (bar s (produce s (pi s i))) j * (columns s L (0,v) j).1) =
        -(∑ j, lg s L (produce s (pi s i)) j * (columns s L (0,v) j).1) := by
      simp only [Fintype.sum_prod_type,Fintype.sum_bool,lg,swap,Bool.not_true,Bool.not_false,
        columns,plus_apply,minus_apply,zero_add,zero_sub]
      ring
    rw [primary_positive] at he
    simp [primary,columns] at he ⊢
    linear_combination -he
  · simpa [primary,columns] using (sub_eq_zero.mpr (primary_positive s L v i).symm)

theorem minus_good (v : Four → Qp) : good s L (columns s L (0,v)) := by
  apply comparison s L _ (primary_zero s L v)
  intro x hx hu
  have ho (i : Tag) : ord s x i = 0 := by
    have hm := hu i
    rw [Padic.norm_eq_zpow_neg_valuation (image_ne hx.nz i),
      zpow_eq_one_iff_right₀ (Nat.cast_nonneg _) (by exact_mod_cast prime.ne_one),neg_eq_zero] at hm
    exact hm
  rw [test_formula _ _ _ hx.nz]
  simp [ho,Fintype.sum_prod_type,columns,equal_logs L hx hu]

theorem all_good (d : Dir) : good s L (columns s L d) := by
  obtain ⟨a,v⟩ := d
  intro x hx
  have he : columns s L (a,v) = (fun _ => (a,(0:Qp))) + columns s L (0,v) := by
    funext i
    rcases i with ⟨i,b⟩
    cases b <;> simp [columns,sub_eq_add_neg]
  have ha := constant_good s L a x hx
  have hv := minus_good s L v x hx
  rw [he]
  simpa only [test,Pi.add_apply,map_add,Finset.sum_add_distrib,zero_add] using
    congrArg₂ (· + ·) ha hv

lemma first_eq {c : Tuple Four Qp} (hc : good s L c) :
    (U s L).mulVecLin (total c) = 0 := by
  funext i
  have hu := (supported s (unit i) (unit_products s i).1).unit
  have he := hc _ hu
  rw [test_formula _ _ _ hu.nz] at he
  change ∑ j, U s L i j * total c j = 0
  simp only [unit_order,Fintype.sum_prod_type,Fintype.sum_bool,same_unit,total] at he ⊢
  linear_combination -he

theorem ordinary_rank : PlusRank (U s L).mulVecLin := by
  apply plus_rank (upper s L) _ (invertible s)
  intro a
  have he := first_eq s L (constant_good s L (a/2))
  have ht : total (fun _ : Tag => (a/2,(0:Qp))) = fun _ => a := by
    funext i
    simp only [total]
    ring
  rwa [ht] at he

lemma determine {c d : Tuple Four Qp} (hc : good s L c) (hd : good s L d)
    (h : ∀ j, (c j).1 = (d j).1) : c = d := by
  funext j
  apply Prod.ext (h j)
  have hu := (primary_supported s j).unit
  have h₁ := hc _ hu
  have h₂ := hd _ hu
  rw [test_orders,sub_eq_zero] at h₁ h₂
  simp only [h] at h₁
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (gen_products s j.1).2.2.ne') (h₁.trans h₂.symm)

theorem sufficient {c : Tuple Four Qp} (hc : good s L c) : ∃ d, columns s L d = c := by
  obtain ⟨a,ha⟩ := ordinary_rank s L _ (first_eq s L hc)
  let d : Dir := (a/2,fun i => (c (i,true)).1-a/2)
  refine ⟨d,determine s L (all_good s L d) hc ?_⟩
  rintro ⟨i,b⟩
  have he := ha i
  unfold total at he
  cases b <;> simp [columns,d]
  linear_combination -he

end Gross.Twin
