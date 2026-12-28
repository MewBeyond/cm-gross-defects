import Gross.BinomialLimit
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! Passage to the limit in the binomial expansion. A real summable
majorant controls the tails uniformly in the outer index. -/

noncomputable section
namespace Gross.LogLimit

open Filter Finset
open scoped Topology
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime]

def major (r : ℝ) (j : ℕ) := ((j+1:ℕ):ℝ) * r^(j+1)

lemma major_sum (z : ℚ_[p]) (h : ‖z‖ < 1) : Summable (major ‖z‖) := by
  have hs : Summable (fun n : ℕ => (n:ℝ) * ‖z‖^n) := by
    simpa only [pow_one] using
      (summable_pow_mul_geometric_of_norm_lt_one 1 (r := ‖z‖) (by simpa using h))
  exact (summable_nat_add_iff 1).mpr hs

lemma term_le (z c : ℚ_[p]) (j : ℕ) (hc : ‖c‖ ≤ 1) :
    ‖term z c j‖ ≤ major ‖z‖ j := by
  rw [term,norm_div,norm_mul,norm_pow,div_eq_mul_inv,← Nat.cast_add_one,major,
    mul_comm (((j+1):ℕ):ℝ) _]
  exact mul_le_mul (mul_le_of_le_one_left (by positivity) hc)
    (Normalized.denom p (j+1) (by omega)) (by positivity) (by positivity)

def localTerm (z : ℚ_[p]) (j : ℕ) := term z ((-1:ℚ_[p])^j) j

def series (z : ℚ_[p]) := ∑' j, localTerm z j

lemma local_le (z : ℚ_[p]) (j : ℕ) : ‖localTerm z j‖ ≤ major ‖z‖ j :=
  term_le z _ _ (by simp)

lemma summed (z : ℚ_[p]) (h : ‖z‖ < 1) : HasSum (localTerm z) (series z) :=
  (Summable.of_norm_bounded (major_sum z h) (local_le z)).hasSum

lemma tendsto_term (z : ℚ_[p]) (j : ℕ) :
    Tendsto (fun n => term z (coeff p n j) j) atTop (𝓝 (localTerm z j)) :=
  ((limit p j).mul_const (z^(j+1))).div_const (j+1)

theorem tendsto_series (z : ℚ_[p]) (hz : ‖z‖ < 1) :
    Tendsto (difference (1+z)) atTop (𝓝 (series z)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he : 0 < ε/2 := half_pos hε
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((major_sum z hz).tendsto_atTop_zero.eventually
    (gt_mem_nhds he))
  have h : ∀ᶠ n in atTop, ∀ j ∈ range N, ‖term z (coeff p n j) j - localTerm z j‖ < ε/2 := by
    rw [eventually_all_finset]
    intro j _
    simpa only [dist_eq_norm] using (Metric.tendsto_nhds.mp (tendsto_term z j) (ε/2) he)
  filter_upwards [h] with n hn
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply Normalized.norm_sum ((expansion z n).sub (summed z hz)) _ he.le
  intro j
  by_cases hj : j < N
  · exact (hn j (mem_range.mpr hj)).le
  · rw [sub_eq_add_neg]
    apply (Padic.nonarchimedean _ _).trans
    rw [norm_neg]
    exact (max_le (term_le z _ j (coeff_le n j)) (local_le z j)).trans
      (le_of_lt (hN j (le_of_not_gt hj)))

end Gross.LogLimit
