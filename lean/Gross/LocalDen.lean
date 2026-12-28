import Gross.TraceTable
import Gross.Principal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed

/-! Removing a possible p-power denominator from a rational trace by
testing the full set of local embeddings. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue PadicInt
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {d : Table}

def HasDen (p : ℕ) (x : FieldK) : Prop :=
  ∃ n : ℕ, IsIntegral ℤ ((p:FieldK)^n * x)

variable {x y : FieldK}

lemma HasDen.int (p : ℕ) (h : IsIntegral ℤ x) : HasDen p x :=
  ⟨0,by simpa using h⟩

omit [Fact p.Prime] in
lemma HasDen.mul (a : HasDen p x) (b : HasDen p y) : HasDen p (x*y) := by
  obtain ⟨m,hm⟩ := a
  obtain ⟨n,hn⟩ := b
  refine ⟨m+n,?_⟩
  rw [pow_add,mul_mul_mul_comm]
  exact hm.mul hn

omit [Fact p.Prime] in
lemma HasDen.pow (a : HasDen p x) (m : ℕ) : HasDen p (x^m) := by
  obtain ⟨n,hn⟩ := a
  exact ⟨n*m,by rw [pow_mul,← mul_pow]; exact hn.pow m⟩

lemma rational_integral (q : ℚ) (n : ℕ) (hq : IsIntegral ℤ ((p:ℚ)^n*q))
    (hb : ‖algebraMap ℚ ℚ_[p] q‖ ≤ 1) : ∃ a : ℤ, (a:ℚ) = q := by
  obtain ⟨z,hz⟩ := IsIntegrallyClosed.isIntegral_iff.mp hq
  change (z:ℚ) = (p:ℚ)^n*q at hz
  let w : ℤ_[p] := ⟨_,hb⟩
  have he : (z:ℤ_[p]) = (↑(p^n:ℕ)) * w := by
    apply PadicInt.ext
    have hm := congrArg (algebraMap ℚ ℚ_[p]) hz
    rw [map_intCast,map_mul,map_pow,map_natCast] at hm
    push_cast
    exact hm
  have hd : (↑(p^n:ℕ) : ℤ) ∣ z := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hh := congrArg (toZModPow (p := p) n) he
    rwa [map_intCast,map_mul,map_natCast,ZMod.natCast_self,zero_mul] at hh
  obtain ⟨a,ha⟩ := hd
  rw [ha,Int.cast_mul,Int.cast_natCast,Nat.cast_pow] at hz
  exact ⟨a,mul_left_cancel₀ (pow_ne_zero n (Nat.cast_ne_zero.mpr hp.out.ne_zero)) hz⟩

lemma local_trace (h : CheckedRoots p d) (s : Separate p d)
    (hd : HasDen p x) (hn : ∀ j, ‖embedding h j x‖ ≤ 1) :
    ∃ a : ℤ, (a:ℚ) = Algebra.trace ℚ FieldK x := by
  obtain ⟨n,hi⟩ := hd
  refine rational_integral (p := p) _ n ?_ ?_
  · have he : IsIntegral ℤ (Algebra.trace ℚ FieldK ((p:FieldK)^n * x)) :=
      Algebra.isIntegral_trace hi
    have hm : (p:FieldK)^n * x = (p:ℚ)^n • x := by
      rw [Algebra.smul_def,map_pow,map_natCast]
    rwa [hm,map_smul,smul_eq_mul] at he
  · rw [trace_table h s]
    suffices ∀ t : Finset Label, ‖∑ j ∈ t, embedding h j x‖ ≤ 1 from this _
    intro t
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi]
      exact (Padic.nonarchimedean _ _).trans (max_le (hn i) ih)

end Gross.OcticField
