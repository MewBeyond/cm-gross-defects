import Gross.GlobalUnits

/-! An intrinsic statement of the local model. Only field elements,
integrality, embeddings, a logarithm and valuations enter this test. -/

noncomputable section
namespace Gross.OcticField

open OcticData Residue
set_option autoImplicit false

variable {p : ℕ} [hp : Fact p.Prime] {d : Table} (h : CheckedRoots p d)
    (L : Normalized p) (c : Tuple Four ℚ_[p])

def evaluateOrder (x : FieldK) :=
  ∑ i : Label, (valAt h x i : ℚ_[p]) * (c i).2

lemma when_integral {x : FieldK} {v : Label → ℕ} (ho : Orders h x v) :
    evaluateOrder h c x = orderSum v c := by
  rw [evaluateOrder,Fintype.sum_prod_type]
  simp [ord_value h ho,orderSum]

theorem all_p_units :
    c ∈ space h L ↔ ∀ x : FieldK, Away p x → logSum h L x c = evaluateOrder h c x := by
  constructor
  · intro hc x e
    change Principal h L c at hc
    obtain ⟨n,v,hs,hv⟩ := clear_prime h e
    have ha := hc _ _ hs hv
    rw [← when_integral h c hv] at ha
    have hf : Supported p (p:FieldK) :=
      ⟨by simpa using (show IsIntegral ℤ ((p:ℤ):FieldK) from isIntegral_algebraMap),
       1,1,isIntegral_one,by simp⟩
    have hg : Orders h (p:FieldK) (fun _ => 1) := by
      intro i
      exact ⟨1,isUnit_one,by simp⟩
    have hz := hc _ _ hf hg
    have hp' : logSum h L (p:FieldK) c = 0 := by simp [logSum,logAt,L.at_p]
    rw [hp'] at hz
    have ht : (∑ i : Label, (c i).2) = 0 := by
      rw [Fintype.sum_prod_type]
      simpa [Fintype.sum_bool,orderSum] using hz.symm
    have hm (i : Label) : logAt h L ((p:FieldK)^n*x) i = logAt h L x i := by
      have hq : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have hn : embedding h i x ≠ 0 := (map_ne_zero_iff _ (embedding h i).injective).mpr e.nz
      rw [logAt,logAt,map_mul,map_pow,map_natCast,L.mul _ _ (pow_ne_zero _ hq) hn,
        L.power hq,L.at_p,mul_zero,zero_add]
    simp only [logSum,hm,evaluateOrder,shift_order h e.nz,Int.cast_add,Int.cast_natCast,
      add_mul,Finset.sum_add_distrib,← Finset.mul_sum,ht,mul_zero,zero_add] at ha
    simpa only [logSum,evaluateOrder,Finset.sum_add_distrib] using ha
  · intro H x v hx hv
    exact (H x hx.away).trans (when_integral h c hv)

end Gross.OcticField
