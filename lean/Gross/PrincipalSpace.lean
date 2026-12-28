import Gross.AllRelations

/-! The space of all local coefficient tuples annihilating the diagonal
relations. Projection to individual factors defines the local maps.
There is no dimension or reciprocity assumption in its definition. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue Module
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime] {d : Table} (h : CheckedRoots p d) (L : Normalized p)

def space : Submodule ℚ_[p] (Tuple Four ℚ_[p]) where
  carrier := {c | Principal h L c}
  zero_mem' := by
    intro x v _ _
    simp [logSum,orderSum]
  add_mem' := by
    intro a b ha hb x v hx hv
    have ht (c u : Tuple Four ℚ_[p]) : logSum h L x (c+u) =
        logSum h L x c + logSum h L x u := by
      rw [logSum,logSum,logSum,← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.add_apply,Prod.fst_add]
      ring
    rw [ht,ha x v hx hv,hb x v hx hv,orderSum,orderSum,orderSum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.add_apply,Prod.snd_add]
    ring
  smul_mem' := by
    intro a c hc x v hx hv
    have ht : logSum h L x (a • c) = a * logSum h L x c := by
      rw [logSum,logSum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [Pi.smul_apply,Prod.smul_fst,smul_eq_mul]
      ring
    rw [ht,hc x v hx hv,orderSum,orderSum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Pi.smul_apply,Prod.smul_snd,smul_eq_mul]
    ring

def restrictions (i : Label) : space h L →ₗ[ℚ_[p]] ℚ_[p] × ℚ_[p] :=
  (LinearMap.proj i).comp (space h L).subtype

def fromSigned : ℚ_[p] × (Four → ℚ_[p]) →ₗ[ℚ_[p]] Tuple Four ℚ_[p] :=
  LinearMap.pi (signed (minusMatrix h L).mulVecLin)

lemma fromSigned_inj : Function.Injective (fromSigned h L) := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨a,x⟩ h0
  have he := LinearMap.mem_ker.mp h0
  have ht (i : Four) : a+x i = 0 ∧ a-x i = 0 := by
    have h1 := congrFun he (i,true)
    have h2 := congrFun he (i,false)
    change signed _ (i,true) (a,x) = 0 at h1
    change signed _ (i,false) (a,x) = 0 at h2
    rw [plus_apply] at h1
    rw [minus_apply] at h2
    exact ⟨congrArg Prod.fst h1,congrArg Prod.fst h2⟩
  have ha : a = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := ℚ_[p]))
    linear_combination (ht (false,false)).1 + (ht (false,false)).2
  exact Prod.ext ha (funext fun i => (sub_eq_zero.mp (ht i).2).symm.trans ha)

lemma range_le (s : Separate p d) (r : Verified p d) (hd : Divisors p d) (ht : Doubled d) :
    LinearMap.range (fromSigned h L) ≤ space h L := by
  rintro _ ⟨⟨a,t⟩,rfl⟩
  have he : fromSigned h L (a,t) = (fun _ => (a,(0:ℚ_[p]))) + minusTuple h L t := by
    funext i
    change signed _ i (a,t) = _
    rcases i with ⟨i,b⟩
    cases b <;> simp [minusTuple,sub_eq_add_neg]
  rw [he]
  exact (space h L).add_mem (constant_principal L h s a)
    (minus_principal h L t s r hd ht)

theorem character_data (s : Separate p d) (r : Verified p d) (hd : Divisors p d)
    (ht : Doubled d) : CharacterData h L (restrictions h L) where
  separates c e := Subtype.ext (funext e)
  cyclotomic a := ⟨⟨_,constant_principal L h s a⟩,fun _ => rfl⟩
  dimension := by
    have he := Submodule.finrank_mono (range_le h L s r hd ht)
    rw [LinearMap.finrank_range_of_inj (fromSigned_inj h L),Module.finrank_prod,
      Module.finrank_self,finrank_pi] at he
    simpa [Four] using he
  diagonal w := w.property

end Gross.OcticField
