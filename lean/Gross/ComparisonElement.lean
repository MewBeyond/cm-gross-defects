import Gross.AwayUnits
import Gross.OneSided

/-! Construct a comparison element with the same valuations as x².
All ideal exponents in the two tables divide two. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue PadicInt
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} {d : Table}

def exponentFactor (d : Table) (i : Four) := 2 / (gen d i).h

def Doubled (d : Table) : Prop := ∀ i, (gen d i).h * exponentFactor d i = 2

theorem double509 : Doubled at509 := by unfold Doubled; decide +kernel
theorem double1619 : Doubled at1619 := by unfold Doubled; decide +kernel

def primary (d : Table) (j : Label) : FieldK :=
  if j.2 then element (gen d j.1).g else conjugate (element (gen d j.1).g)

def aligned (d : Table) (v : Label → ℕ) (j : Label) :=
  primary d j ^ (exponentFactor d j.1 * v j)

def compareWith (d : Table) (v : Label → ℕ) : FieldK := ∏ j, aligned d v j

variable [hp : Fact p.Prime] (h : CheckedRoots p d)

lemma pos_away (hd : Divisors p d) (i : Four) : Away p (element (gen d i).g) := by
  obtain ⟨_,hi,hf,he⟩ := global_product hd i
  exact Supported.away ⟨hi,_,_,hf,he⟩

lemma primary_away (hd : Divisors p d) (j : Label) : Away p (primary d j) := by
  obtain ⟨i,b⟩ := j
  cases b
  · exact (pos_away hd i).bar
  · exact pos_away hd i

lemma compare_away (hd : Divisors p d) (v : Label → ℕ) : Away p (compareWith d v) :=
  Away.prod (fun i => (primary_away hd i).pow _)

lemma order_norm {x : FieldK} {v : Label → ℕ} (e : Orders h x v) (j : Label) :
    ‖embedding h j x‖ = ‖(p:ℚ_[p])‖^(v j) := by
  obtain ⟨u,hu,he⟩ := e j
  rw [he,norm_mul,norm_pow,show ‖(u:ℚ_[p])‖ = 1 from PadicInt.isUnit_iff.mp hu,mul_one]

lemma primary_norm (r : Verified p d) (i j : Label) :
    ‖embedding h j (primary d i)‖ =
      if i = j then ‖(p:ℚ_[p])‖^(gen d i.1).h else 1 := by
  obtain ⟨a,b⟩ := i
  obtain ⟨c,f⟩ := j
  have e : Orders h (element (gen d a).g) (selected a (gen d a).h) := valuations h r a
  by_cases he : a = c
  · subst c
    cases b <;> cases f <;> simp [primary,opposite,order_norm h e,selected]
  · cases b <;> cases f <;> simp [primary,opposite,order_norm h e,selected,he]

lemma compare_norm (r : Verified p d) (ht : Doubled d) (v : Label → ℕ) (j : Label) :
    ‖embedding h j (compareWith d v)‖ = ‖(p:ℚ_[p])‖^(2*v j) := by
  rw [compareWith,map_prod,norm_prod,Finset.prod_eq_single j]
  · rw [aligned,map_pow,norm_pow,primary_norm h r,if_pos rfl,← pow_mul,← mul_assoc,ht]
  · intro i _ hi
    rw [aligned,map_pow,norm_pow,primary_norm h r,if_neg hi,one_pow]
  · simp

lemma balanced (r : Verified p d) (ht : Doubled d) {x : FieldK}
    {v : Label → ℕ} (e : Orders h x v) (j : Label) :
    ‖embedding h j (x^2 / compareWith d v)‖ = 1 := by
  have hn : ‖(p:ℚ_[p])‖ ≠ 0 := norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  rw [map_div₀,map_pow,norm_div,norm_pow,order_norm h e,compare_norm h r ht,← pow_mul,
    mul_comm (v j),div_self (pow_ne_zero _ hn)]

end Gross.OcticField
