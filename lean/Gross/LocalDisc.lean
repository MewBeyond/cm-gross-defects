import Gross.LogProperties

/-! The small principal units. The same generator works for the
argument at odd primes and at two. -/

noncomputable section
namespace Gross.Local

set_option autoImplicit false
variable {p : ℕ} [hp : Fact p.Prime] {x y : ℚ_[p]}

def Disc (x : ℚ_[p]) : Prop := ‖x-1‖ ≤ (p:ℝ)⁻¹^2

lemma Disc.unit (hx : Disc x) : ‖x‖ = 1 := by
  have hl : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have he : ‖x-1‖ < ‖(1:ℚ_[p])‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt hx (pow_lt_one₀ (by positivity) hl (by decide))
  exact (Padic.norm_eq_of_norm_sub_lt_right he).trans norm_one

lemma Disc.nz (hx : Disc x) : x ≠ 0 := norm_ne_zero_iff.mp (hx.unit.trans_ne one_ne_zero)

lemma Disc.mul (hx : Disc x) (hy : Disc y) : Disc (x*y) := by
  have h := Padic.nonarchimedean (x*(y-1)) (x-1)
  rw [show x*(y-1)+(x-1) = x*y-1 by ring,norm_mul,hx.unit,one_mul] at h
  exact h.trans (max_le hy hx)

lemma Disc.pow (hx : Disc x) (n : ℕ) : Disc (x^n) := by
  induction n with
  | zero => rw [Disc,pow_zero,sub_self,norm_zero]; positivity
  | succ n ih => rw [pow_succ]; exact ih.mul hx

lemma Disc.distance (hy : Disc y) (x : ℚ_[p]) : ‖x/y-1‖ = ‖x-y‖ := by
  rw [div_sub_one hy.nz,norm_div,hy.unit,div_one]

lemma Disc.div (hx : Disc x) (hy : Disc y) : Disc (x/y) := by
  rw [Disc,hy.distance]
  have h := Padic.nonarchimedean (x-1) (-(y-1))
  rw [show x-1 + -(y-1) = x-y by ring,norm_neg] at h
  exact h.trans (max_le hx hy)

variable (L : Normalized p)

theorem log_norm (hx : Disc x) : ‖L.value x‖ = ‖x-1‖ := by
  by_cases he : x = 1
  · simp [he]
  have lt : (p:ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hm : ‖x-1‖ ≤ (p:ℝ)⁻¹ := le_trans hx (by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) lt.le)
  have h := L.remainder _ hm (Or.inr hx)
  rw [add_comm 1,sub_add_cancel] at h
  exact Padic.norm_eq_of_norm_sub_lt_right (h.trans_lt
    (mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr he)) lt))

theorem log_dist (hx : Disc x) (hy : Disc y) :
    dist (L.value x) (L.value y) = dist x y := by
  rw [dist_eq_norm,dist_eq_norm,← L.quotient _ _ hx.nz hy.nz,log_norm L (hx.div hy),hy.distance]

def generator (p : ℕ) [Fact p.Prime] : ℚ_[p] := 1 + (p:ℚ_[p])^2

lemma basic (p : ℕ) [Fact p.Prime] : ‖generator p - 1‖ = (p:ℝ)⁻¹^2 := by
  rw [generator,add_sub_cancel_left,norm_pow,Padic.norm_p]

lemma inside (p : ℕ) [Fact p.Prime] : Disc (generator p) := (basic p).le

lemma nonzero : L.value (generator p) ≠ 0 := by
  have hp0 : (0:ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  apply norm_ne_zero_iff.mp
  rw [log_norm L (inside p),basic]
  positivity

include L in
theorem approximate (hx : Disc x) {ε : ℝ} (he : 0 < ε) :
    ∃ n : ℕ, dist (generator p ^ n) x < ε := by
  let z := L.value (generator p)
  have hn : z ≠ 0 := nonzero L
  have hz : 0 < ‖z‖ := norm_pos_iff.mpr hn
  have ht : ‖L.value x / z‖ ≤ 1 := by
    rw [norm_div,div_le_iff₀ hz,one_mul,log_norm L hx]
    simpa only [z,log_norm L (inside p),basic] using (show ‖x-1‖ ≤ (p:ℝ)⁻¹^2 from hx)
  let a : ℤ_[p] := ⟨_,ht⟩
  obtain ⟨n,ha⟩ := Metric.mem_closure_range_iff.mp (PadicInt.denseRange_natCast a)
    (ε/‖z‖) (div_pos he hz)
  rw [dist_eq_norm] at ha
  change ‖L.value x / z - (n:ℚ_[p])‖ < ε/‖z‖ at ha
  have h := (lt_div_iff₀ hz).mp ha
  rw [← norm_mul,sub_mul,div_mul_cancel₀ _ hn] at h
  refine ⟨n,?_⟩
  rw [dist_comm,← log_dist L hx ((inside p).pow n),L.power (inside p).nz,dist_eq_norm]
  exact h

end Gross.Local
