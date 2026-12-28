import Gross.AwayUnits

/-! The signed pair at a constant logarithmic coefficient kills
every principal relation, by the full norm. -/

noncomputable section
namespace Gross

open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] (L : Normalized p)

lemma Normalized.total {ι : Type} [Fintype ι] (a : ι → ℚ_[p]) (h : ∀ i, a i ≠ 0) :
    L.value (∏ i, a i) = ∑ i, L.value (a i) := by
  suffices ∀ t : Finset ι, L.value (∏ i ∈ t, a i) = ∑ i ∈ t, L.value (a i) from this _
  intro t
  induction t using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi,L.mul _ _ (h i)
      (Finset.prod_ne_zero_iff.mpr fun j _ => h j),ih]

namespace OcticField
open OcticData Residue

lemma supported_norm {x : FieldK} (h : Supported p x) :
    ∃ m : ℕ, (Algebra.norm ℚ x)^2 = ((p:ℚ)^m)^2 := by
  obtain ⟨hx,n,y,hy,he⟩ := h
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hy)
  change (a:ℚ) = _ at ha
  change (b:ℚ) = _ at hb
  have hq : (a:ℚ)*b = (p:ℚ)^(n*8) := by
    rw [ha,hb,← map_mul,he,← map_natCast (algebraMap ℚ FieldK) p,← map_pow,
      Algebra.norm_algebraMap,degree_eight,pow_mul]
  have hz : a*b = (p:ℤ)^(n*8) := by exact_mod_cast hq
  have hd : a.natAbs ∣ p^(n*8) := by
    refine ⟨b.natAbs,?_⟩
    simpa [Int.natAbs_mul] using (congrArg Int.natAbs hz.symm)
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp.out).mp hd
  refine ⟨m,?_⟩
  rw [← ha]
  rcases Int.natAbs_eq_iff.mp hm with H|H <;> rw [H] <;> push_cast <;> ring

lemma zero_total {d : Table} (h : CheckedRoots p d) (s : Separate p d)
    {x : FieldK} (e : Supported p x) : (∑ i : Label, logAt h L x i) = 0 := by
  have hn (i : Label) : embedding h i x ≠ 0 :=
    (map_ne_zero_iff _ (embedding h i).injective).mpr e.away.nz
  let r := algebraMap ℚ ℚ_[p] (Algebra.norm ℚ x)
  have hr : r ≠ 0 := by
    unfold r
    rw [norm_table h s]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hn _
  obtain ⟨m,hm⟩ := supported_norm e
  have hh : r^2 = ((p:ℚ_[p])^m)^2 := by
    unfold r
    rw [← map_pow,hm,map_pow,map_pow,map_natCast]
  have he := congrArg L.value hh
  have hp0 : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  rw [L.power hr,L.power (pow_ne_zero _ hp0),L.power hp0,L.at_p,mul_zero,mul_zero] at he
  have hf : L.value r = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
  unfold logAt
  rw [← Finset.mul_sum,← L.total _ hn,← norm_table h s,hf,mul_zero]

theorem constant_principal {d : Table} (h : CheckedRoots p d) (s : Separate p d) (a : ℚ_[p]) :
    Principal h L (fun _ => (a,0)) := by
  intro x v e _
  have he := zero_total L h s e
  rw [Fintype.sum_prod_type] at he
  simp only [Fintype.sum_bool] at he
  simp [logSum,orderSum,← add_mul,← Finset.sum_mul,he]

end OcticField
end Gross
