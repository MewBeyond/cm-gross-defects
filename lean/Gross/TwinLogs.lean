import Gross.TwinIntegral

/-! Two vanishing results for normalized logarithms. The first uses
the absolute norm. The second uses the archimedean trace argument
on the quotient by complex conjugation. -/

noncomputable section
namespace Gross.Twin

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {s : Bool} {x : K s}

lemma supported_norm (h : Supported s x) :
    ∃ m : ℕ, (Algebra.norm ℚ x)^2 = ((101:ℚ)^m)^2 := by
  obtain ⟨hx,n,y,hy,he⟩ := h
  obtain ⟨a,ha⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
  obtain ⟨b,hb⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hy)
  change (a:ℚ) = _ at ha
  change (b:ℚ) = _ at hb
  have hq : (a:ℚ)*b = (101:ℚ)^(n*8) := by
    rw [ha,hb,← map_mul,he,← map_ofNat (algebraMap ℚ (K s)) 101,← map_pow,
      Algebra.norm_algebraMap,degree_eight,pow_mul]
  have hz : a*b = (101:ℤ)^(n*8) := by exact_mod_cast hq
  have hd : a.natAbs ∣ 101^(n*8) := by
    refine ⟨b.natAbs,?_⟩
    simpa [Int.natAbs_mul] using (congrArg Int.natAbs hz.symm)
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow prime).mp hd
  refine ⟨m,?_⟩
  rw [← ha]
  rcases Int.natAbs_eq_iff.mp hm with H|H <;> rw [H] <;> push_cast <;> ring

lemma image_ne (hx : x ≠ 0) (i : Tag) : emb s i x ≠ 0 :=
  (map_ne_zero_iff _ (emb s i).injective).mpr hx

variable (L : Normalized 101)

lemma sum_zero (h : Supported s x) : (∑ j, lg s L x j) = 0 := by
  have hn := image_ne h.unit.nz
  let r := algebraMap ℚ Qp (Algebra.norm ℚ x)
  have hr : r ≠ 0 := by
    unfold r
    rw [norm_table s]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  obtain ⟨m,hm⟩ := supported_norm h
  have hh : r^2 = ((101:Qp)^m)^2 := by
    unfold r
    rw [← map_pow,hm,map_pow,map_pow,map_ofNat]
  have he := congrArg L.value hh
  have hp0 : (101:Qp) ≠ 0 := by norm_num
  have hp : L.value 101 = 0 := L.at_p
  rw [L.power hr,L.power (pow_ne_zero _ hp0),L.power hp0,hp,mul_zero,mul_zero] at he
  have hf : L.value r = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
  unfold lg
  rw [← Finset.mul_sum,← L.total _ hn,← norm_table s,hf,mul_zero]

theorem total_zero (h : PUnit s x) : (∑ j, lg s L x j) = 0 := by
  obtain ⟨a,ha⟩ := h.num
  obtain ⟨b,hb⟩ := h.den
  have hs : Supported s ((101:K s)^a*x) := by
    refine ⟨ha,a+b,_,hb,?_⟩
    rw [mul_mul_mul_comm,mul_inv_cancel₀ h.nz,mul_one,← pow_add]
  have hp0 : (101:Qp) ≠ 0 := by norm_num
  have hp : L.value 101 = 0 := L.at_p
  have he (i : Tag) : lg s L ((101:K s)^a*x) i = lg s L x i := by
    rw [lg,lg,map_mul,map_pow,map_ofNat,L.mul _ _ (pow_ne_zero _ hp0) (image_ne h.nz i),
      L.power hp0,hp,mul_zero,zero_add]
  simpa only [he] using sum_zero L hs

theorem equal_logs (h : PUnit s x) (hu : ∀ j, ‖emb s j x‖ = 1) (i : Four) :
    lg s L x (i,true) = lg s L x (i,false) := by
  have e := h.div h.bar
  obtain ⟨m,hm,he⟩ := bounded_order e.nz e.num
    (by rintro ⟨j,b⟩; rw [map_div₀,swap,norm_div,hu,hu,div_one])
    (by
      intro σ
      have hn : σ x ≠ 0 := (map_ne_zero_iff _ σ.injective).mpr h.nz
      rw [map_div₀,complex_action,norm_div,Complex.norm_conj,div_self (norm_ne_zero_iff.mpr hn)])
  have ht := L.power (image_ne e.nz (i,true)) m
  rw [← map_pow,he,map_one,L.log_one,map_div₀,L.quotient _ _ (image_ne h.nz _)
    (image_ne h.bar.nz _),swap] at ht
  have hz := sub_eq_zero.mp ((mul_eq_zero.mp ht.symm).resolve_left (Nat.cast_ne_zero.mpr hm.ne'))
  exact congrArg (_ * ·) hz

end Gross.Twin
