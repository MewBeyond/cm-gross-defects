import Gross.SquareClass
import Mathlib.NumberTheory.Padics.ProperSpace

/-! A compactness version of Hensel lifting for finitely many equations.
The differential is specified only modulo p. -/

noncomputable section
namespace Gross.Disc

open PadicInt Function
set_option autoImplicit false
set_option maxHeartbeats 900000

variable {p : ℕ} [hp : Fact p.Prime] {I : Type}

abbrev Tuple (I : Type) (p : ℕ) [Fact p.Prime] := I → ℤ_[p]

def red (x : Tuple I p) : I → ZMod p := fun i => toZMod (x i)

lemma red_lift (v : I → ZMod p) : ∃ x : Tuple I p, red x = v := by
  refine ⟨fun i => ((v i).val : ℤ_[p]),funext fun i => ?_⟩
  exact (map_natCast toZMod (v i).val).trans (ZMod.natCast_zmod_val (v i))

lemma red_zero (z : ℤ_[p]) : toZMod z = 0 ↔ (p : ℤ_[p]) ∣ z := by
  rw [LocalSquare.residue_zero,norm_lt_one_iff_dvd]

lemma red_eq (x y : ℤ_[p]) : toZMod x = toZMod y ↔ (p : ℤ_[p]) ∣ x-y := by
  rw [← sub_eq_zero,← map_sub,red_zero]

lemma powers_zero (x : ℤ_[p]) (h : ∀ n : ℕ, (p : ℤ_[p])^n ∣ x) : x = 0 := by
  apply ext_of_toZModPow.mp
  intro n
  rw [map_zero,← RingHom.mem_ker,ker_toZModPow,Ideal.mem_span_singleton]
  exact h n

lemma closed_div (a : ℤ_[p]) : IsClosed {x : ℤ_[p] | a ∣ x} := by
  have h : {x : ℤ_[p] | a ∣ x} = Set.range (fun y : ℤ_[p] => a*y) := by
    ext x
    exact exists_congr fun _ => eq_comm
  rw [h]
  exact (isCompact_range (continuous_const.mul continuous_id)).isClosed

/-- At each approximation the first order correction induces a
specified map of the residue space when the scale is divisible by p. -/
def Differential (f : Tuple I p → Tuple I p) (z : Tuple I p)
    (D : (I → ZMod p) → (I → ZMod p)) : Prop :=
  ∀ x : Tuple I p, red x = red z → ∀ (y : Tuple I p) (a : ℤ_[p]), toZMod a = 0 →
  ∃ b : Tuple I p, f (x+a • y) = f x + a • b ∧ red b = D (red y)

variable {f : Tuple I p → Tuple I p} {z : Tuple I p}
    {D : (I → ZMod p) → (I → ZMod p)}

def approx (f : Tuple I p → Tuple I p) (z : Tuple I p) (n : ℕ) :=
  {x : Tuple I p | red x = red z ∧ ∀ i, (p : ℤ_[p])^(n+1) ∣ f x i}

lemma closed_approx (hf : Continuous f) (z : Tuple I p) (n : ℕ) :
    IsClosed (approx f z n) := by
  have he : approx f z n =
      (⋂ i, {x : Tuple I p | (p : ℤ_[p]) ∣ x i - z i}) ∩
      ⋂ i, {x : Tuple I p | (p : ℤ_[p])^(n+1) ∣ f x i} := by
    ext x
    simp only [approx,Set.mem_setOf_eq,Set.mem_inter_iff,Set.mem_iInter,funext_iff,red,red_eq]
  rw [he]
  apply IsClosed.inter
  · apply isClosed_iInter
    intro i
    exact (closed_div (p : ℤ_[p])).preimage ((show Continuous (fun x : Tuple I p => x i) from continuous_apply i).sub continuous_const)
  apply isClosed_iInter
  intro i
  exact (closed_div ((p : ℤ_[p])^(n+1))).preimage ((show Continuous (fun x : Tuple I p => x i) from continuous_apply i).comp hf)

lemma approximate (hd : Differential f z D) (hs : Surjective D)
    (hz : red (f z) = 0) (n : ℕ) : (approx f z n).Nonempty := by
  induction n with
  | zero =>
    refine ⟨z,rfl,fun i => ?_⟩
    rw [zero_add,pow_one,← red_zero]
    exact congrFun hz i
  | succ n ih =>
    obtain ⟨x,hx,ht⟩ := ih
    choose v hv using ht
    obtain ⟨w,hw⟩ := hs (-red v)
    obtain ⟨y,hy⟩ := red_lift w
    let a := (p : ℤ_[p])^(n+1)
    have ha : toZMod a = 0 :=
      (red_zero a).mpr (dvd_pow_self _ (Nat.succ_ne_zero n))
    obtain ⟨b,hb,hb'⟩ := hd x hx y a ha
    rw [hy,hw] at hb'
    refine ⟨x+a • y,?_,?_⟩
    · rw [← hx]
      ext i
      simp [red,ha]
    intro i
    rw [hb,Pi.add_apply,Pi.smul_apply,smul_eq_mul,hv i,pow_succ _ (n+1)]
    have hc : (p : ℤ_[p]) ∣ v i + b i := by
      rw [← red_zero,map_add,show toZMod (b i) = -toZMod (v i) from congrFun hb' i,
          add_neg_cancel]
    change a * _ ∣ a * _ + a * _
    rw [← mul_add]
    exact mul_dvd_mul_left a hc

theorem lift_solution [Fintype I] (hf : Continuous f) (hd : Differential f z D)
    (hs : Surjective D) (hz : red (f z) = 0) :
    ∃ x, f x = 0 ∧ red x = red z := by
  have hi (n : ℕ) : approx f z (n+1) ⊆ approx f z n := by
    rintro x ⟨hx,h⟩
    exact ⟨hx,fun i => dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) (h i)⟩
  have hc := closed_approx hf z
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (approx f z) hi (approximate hd hs hz) (hc 0).isCompact hc
  have ht := Set.mem_iInter.mp hx
  refine ⟨x,funext fun i => powers_zero (f x i) (fun n => ?_),(ht 0).1⟩
  exact dvd_trans (pow_dvd_pow _ (Nat.le_succ n)) ((ht n).2 i)

end Gross.Disc
