import Gross.NormStructure
import Gross.LayerArithmetic
import Mathlib.GroupTheory.Index

/-! The size of each cyclic summand measures containment of whole layers. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

variable {n m k : ℕ}

def digit (h : k ≤ n+1) : Coeff n →+* ZMod (101^k) :=
  ZMod.castHom (pow_dvd_pow 101 h) _

lemma digit_zero (h : k ≤ n+1) (x : Coeff n) :
    digit h x = 0 ↔ 101^k ∣ x.val := by
  have he : digit h x = (x.val : ZMod (101^k)) :=
    (congrArg (digit h) (ZMod.natCast_zmod_val x).symm).trans (map_natCast _ _)
  rw [he,ZMod.natCast_eq_zero_iff]

lemma digit_dvd (h : m ≤ n+1) (x : Coeff n) :
    x ∈ (digit h).toAddMonoidHom.ker ↔ (101^m : Coeff n) ∣ x := by
  change digit h x = 0 ↔ _
  constructor
  · intro hx
    obtain ⟨t,ht⟩ := (digit_zero h x).mp hx
    refine ⟨(t : Coeff n),?_⟩
    simpa using (ZMod.natCast_zmod_val x).symm.trans
      (congrArg (Nat.cast : ℕ → Coeff n) ht)
  · rintro ⟨t,rfl⟩
    have he : (101 : ZMod (101^m)) ^ m = 0 := by
      simpa only [Nat.cast_pow,Nat.cast_ofNat] using (ZMod.natCast_eq_zero_iff (101^m) (101^m)).mpr dvd_rfl
    rw [map_mul,map_pow,map_ofNat,he,zero_mul]

lemma digit_kill (h : m+k = n+1) (x : Coeff n) :
    101^m*x = 0 ↔ digit (n := n) (k := k) (by omega) x = 0 := by
  have he : (((101^m*x.val : ℕ) : Coeff n) = 101^m*x) := by
    rw [Nat.cast_mul,Nat.cast_pow,ZMod.natCast_zmod_val,Nat.cast_ofNat]
  rw [← he,digit_zero,ZMod.natCast_eq_zero_iff]
  conv_lhs => lhs; rw [← h,pow_add]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (by positivity),Nat.mul_dvd_mul_left _⟩

lemma depth (h : m+k = n+1) (I : Submodule (Coeff n) (Coeff n)) :
    101^k ≤ Nat.card I ↔ (101^m : Coeff n) ∈ I := by
  have hm : m ≤ n+1 := by omega
  let f := (digit hm).toAddMonoidHom
  have hc : Nat.card f.ker = 101^k := by
    have hs : Surjective f := ZMod.ringHom_surjective (digit hm)
    have e : f.ker.index = 101^m :=
      (Nat.card_congr (QuotientAddGroup.quotientKerEquivOfSurjective f hs).toEquiv).trans
        (Nat.card_zmod _)
    have hu := f.ker.index_mul_card
    rw [e,card_coeff] at hu
    conv_rhs at hu => rw [← h,pow_add]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) hu
  have hx {x y : Coeff n} (e : x ∈ I) (d : x ∣ y) : y ∈ I := by
    obtain ⟨c,rfl⟩ := d
    rw [mul_comm]
    exact I.smul_mem _ e
  rw [← hc]
  constructor
  · intro hs
    by_contra he
    have hi : I.toAddSubgroup ≤ f.ker := by
      intro x h'
      rcases chain n (101^m) x with d|d
      · exact (digit_dvd hm x).mpr d
      exact (he (hx h' d)).elim
    have eq := AddSubgroup.eq_of_le_of_card_ge hi hs
    have : (101^m : Coeff n) ∈ I.toAddSubgroup :=
      eq.symm ▸ (show (101^m : Coeff n) ∈ f.ker from (digit_dvd hm _).mpr dvd_rfl)
    exact he this
  · intro he
    exact AddSubgroup.card_le_of_le (show f.ker ≤ I.toAddSubgroup from
      fun x hx' => hx he ((digit_dvd hm x).mp hx'))

end Gross.Norm
