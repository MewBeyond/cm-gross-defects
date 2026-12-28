import Gross.TowerBase

/-! From the numerical disk inequality to the inverse graph and product conditions. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

/-- With v measured additively and v(p) = 1, only the value at
nonzero arguments matters. The origin always belongs to the disk. -/
def inDisk (p : ℕ) (v : K → ℚ) (z : K) : Prop :=
  z = 0 ∨ 1 < ((p : ℚ)-1) * v z

/-- The rationally independent case of the numerical statement of PS.
The transcendence bound is expressed by the finite presentation test. -/
def Numerical (p : ℕ) (v : K → ℚ) (ex : K → K) : Prop :=
  ∀ (S : Type) [Fintype S] (z : S → K), (∀ i, inDisk p v (z i)) →
    LinearIndependent ℚ z →
    Costs ℚ (Sum.elim z (ex ∘ z)) (Fintype.card S)

/-- The identities on the logarithm and the reduction to the disk.
The factor a removes the valuation before taking principal powers. -/
structure DiskLaws (p : ℕ) (v : K → ℚ) (ex L : K → K) : Prop where
  origin : ex 0 = 1
  totals : ∀ (S : Type) [Fintype S] (y : S → K) (c : S → ℤ), (∀ i, y i ≠ 0) →
    L (∏ i, (y i)^(c i)) = ∑ i, c i • L (y i)
  scale : ∀ y : K, y ≠ 0 → ∃ (n : ℕ) (a : K),
    n ≠ 0 ∧ a ≠ 0 ∧ IsAlgebraic ℚ a ∧ inDisk p v (n • L y) ∧ ex (n • L y) = a * y^n

variable {p : ℕ} {v : K → ℚ} {ex L : K → K}

theorem scale_independent {S : Type} {y : S → K} (h : LinearIndependent ℚ y)
    {n : S → ℕ} (hn : ∀ i, n i ≠ 0) : LinearIndependent ℚ (fun i => n i • y i) := by
  let w : S → ℚˣ := fun i => Units.mk0 (n i : ℚ) (by exact_mod_cast hn i)
  have hw : w • y = (fun i => n i • y i) := by
    funext i
    change (n i : ℚ) • y i = n i • y i
    rw [Nat.cast_smul_eq_nsmul]
  rw [← hw]
  exact h.units_smul w

theorem from_disk (hd : DiskLaws p v ex L) (h : Numerical p v ex) : Input L where
  graph S inst y hy hi := by
    choose n a hn ha ae he hx using (fun i => hd.scale (y i) (hy i))
    let z := fun i => n i • L (y i)
    have hz : LinearIndependent ℚ z := scale_independent hi hn
    intro U _ g hg
    apply h S z he hz U g
    let T := known ℚ (Set.range g)
    rintro (i|i)
    · exact T.nsmul_mem (hg (.inr i)) _
    change ex (n i • L (y i)) ∈ T
    rw [hx]
    exact T.mul_mem (include_alg (ae i)) (T.pow_mem (hg (.inl i)) _)
  clear S inst y c hy hz := by
    let t := ∏ i, y i ^ c i
    have ht : t ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => zpow_ne_zero _ (hy i))
    have he : L t = 0 := (hd.totals S y c hy).trans hz
    obtain ⟨n,a,hn,ha,ae,_,e⟩ := hd.scale t ht
    rw [he,smul_zero,hd.origin] at e
    have et : t^n = a⁻¹ := by rw [← one_mul (t^n),← inv_mul_cancel₀ ha,mul_assoc,← e,mul_one]
    exact include_alg (IsAlgebraic.of_pow (Nat.pos_of_ne_zero hn)
      (show IsAlgebraic ℚ (t^n) by rw [et];exact ae.inv))

end Gross.LogTower
