import Gross.OcticField

/-! A common irreducibility proof for the two CM fields. Twice applying
the second power of Frobenius at five acts by negation. -/

noncomputable section
namespace Gross.Twin

open Polynomial Function
open scoped Classical
set_option autoImplicit false

def g (b : Bool) : ℤ[X] :=
  if b then X^8 + C 63 * X^6 + C 483 * X^4 + C 702 * X^2 + C 97
  else X^8 + C 21 * X^6 + C 150 * X^4 + C 417 * X^2 + C 388

local instance prime5 : Fact (Nat.Prime 5) := ⟨by decide +kernel⟩

variable (b : Bool)
lemma monic : (g b).Monic := by cases b <;> simp only [g,if_true,Bool.false_eq_true,if_false] <;> monicity!
lemma degree : (g b).natDegree = 8 := by
  cases b <;> simp only [g,if_true,Bool.false_eq_true,if_false] <;> compute_degree!

def octic {S : Type} [CommRing S] (t : S) : S :=
  if b then t^8+63*t^6+483*t^4+702*t^2+97
  else t^8+21*t^6+150*t^4+417*t^2+388

variable {E : Type} [Field E]

lemma root_eq (x : E) : ((g b).map (Int.castRingHom E)).IsRoot x ↔
    octic b x = 0 := by cases b <;> simp [IsRoot,g,octic]

section
variable [CharP E 5]

lemma step0 (x : E) (h : octic false x = 0) : x^25 = x^5 + 2*x^3 := by
  have hc : (5:E) = 0 := CharP.cast_eq_zero E 5
  have hm : x^8 + 21*x^6 + 150*x^4 + 417*x^2 + 388 = 0 := h
  linear_combination (x^17 - x^15 + x^13 + 2*x^11 + 2*x^9 - x^7 - x^5 + x^3)*hm +
    (-4*x^23 - 26*x^21 - 58*x^19 - 33*x^17 - 74*x^15 - 300*x^13 - 288*x^11 - 46*x^9 + 131*x^7 - 6*x^5 - 78*x^3)*hc

set_option maxHeartbeats 1000000 in
lemma twice0 (x : E) (h : octic false x = 0) : x^25 + 10*x^23 + 40*x^21 + 80*x^19 + 80*x^17 + 34*x^15 + 12*x^13 + 24*x^11 + 16*x^9 = -x := by
  have hc : (5:E) = 0 := CharP.cast_eq_zero E 5
  have hm : x^8 + 21*x^6 + 150*x^4 + 417*x^2 + 388 = 0 := h
  linear_combination (x^17 - x^15 + x^13 + 2*x^11 + 2*x^9 - 2*x^7 + 2*x^5 + 2*x^3 + 2*x)*hm +
    (-2*x^23 - 18*x^21 - 42*x^19 - 17*x^17 - 67*x^15 - 294*x^13 - 266*x^11 - 54*x^9 - 80*x^7 - 382*x^5 - 322*x^3 - 155*x)*hc

lemma step1 (x : E) (h : octic true x = 0) : x^25 = -x^3 - x := by
  have hc : (5:E) = 0 := CharP.cast_eq_zero E 5
  have hm : x^8 + 63*x^6 + 483*x^4 + 702*x^2 + 97 = 0 := h
  linear_combination (x^17 + 2*x^15 + x^13 - x^11 - x^9 - 2*x^5 - 2*x)*hm +
    (-13*x^23 - 122*x^21 - 346*x^19 - 384*x^17 - 70*x^15 + 218*x^13 + 185*x^11 + 213*x^9 + 306*x^7 + 232*x^5 + 281*x^3 + 39*x)*hc

set_option maxHeartbeats 1000000 in
lemma twice1 (x : E) (h : octic true x = 0) : x^9 + 3*x^7 + 3*x^5 + 2*x^3 + x = -x := by
  have hc : (5:E) = 0 := CharP.cast_eq_zero E 5
  have hm : x^8 + 63*x^6 + 483*x^4 + 702*x^2 + 97 = 0 := h
  linear_combination (x)*hm +
    (-12*x^7 - 96*x^5 - 140*x^3 - 19*x)*hc

lemma stable (q : ℤ[X]) (x : E) (h : (q.map (Int.castRingHom E)).IsRoot x) :
    (q.map (Int.castRingHom E)).IsRoot (frobenius E 5 x) := by
  let f := frobenius E 5
  let i := Int.castRingHom E
  have eq : f.comp i = i := Subsingleton.elim _ _
  change (q.map i).eval (f x) = 0
  have hh : (q.map i).eval x = 0 := h
  conv_lhs => rw [← eq,← Polynomial.map_map,eval_map,eval₂_hom]
  rw [hh,map_zero]


lemma fourth (x : E) (h : ((g b).map (Int.castRingHom E)).IsRoot x) :
    (frobenius E 5) ((frobenius E 5) ((frobenius E 5) ((frobenius E 5) x))) = -x ∧
      -x ≠ x := by
  have hc : (5:E) = 0 := CharP.cast_eq_zero E 5
  have hm := (root_eq b x).mp h
  have hs := (root_eq b _).mp (stable _ _ (stable _ _ h))
  have eq (u : E) : (frobenius E 5) ((frobenius E 5) u) = u^25 := by
    change (u^5)^5 = _
    rw [← pow_mul]
  have hn : x ≠ 0 := by
    intro he
    subst x
    cases b
    · norm_num [octic] at hm
      exact one_ne_zero (show (1:E) = 0 by linear_combination 2*hm - 155*hc)
    · norm_num [octic] at hm
      exact one_ne_zero (show (1:E) = 0 by linear_combination 3*hm - 58*hc)
  constructor
  · rw [eq]
    cases b
    · rw [step0 _ hs,eq,step0 _ hm]
      linear_combination twice0 x hm
    · rw [step1 _ hs,eq,step1 _ hm]
      linear_combination twice1 x hm
  · intro hx
    apply hn
    linear_combination 2*hx + x*hc

lemma large_factor {E : Type} [Field E] [CharP E 5] [IsAlgClosed E] (q : ℤ[X]) (hm : q.Monic) (hp : 0 < q.natDegree)
    (hd : q ∣ g b) : 4 < q.natDegree := by
  let i := Int.castRingHom E
  let P := q.map i
  have hn : P ≠ 0 := (hm.map i).ne_zero
  have he : P.natDegree = q.natDegree := hm.natDegree_map i
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P (by
    rw [degree_eq_natDegree hn,he]
    exact_mod_cast hp.ne')
  let S := P.roots.toFinset
  have hs (y : E) : y ∈ S ↔ P.IsRoot y := by
    rw [show S = P.roots.toFinset from rfl,Multiset.mem_toFinset,Polynomial.mem_roots hn]
  let t : S → S := fun y => ⟨frobenius E 5 y.val,(hs _).mpr (stable q _ ((hs _).mp y.2))⟩
  have step (y : S) : (t^[4] y).val = -y.val ∧ -y.val ≠ y.val :=
    fourth b y.val (Polynomial.IsRoot.dvd ((hs _).mp y.2) (Polynomial.map_dvd i hd))
  let y : S := ⟨x,(hs x).mpr hx⟩
  have h8 : IsPeriodicPt t 8 y := by
    change t^[4+4] y = y
    rw [iterate_add_apply]
    exact Subtype.ext (by rw [(step _).1,(step y).1,neg_neg])
  have h4 : ¬ IsPeriodicPt t 4 y := fun e =>
    (step y).2 ((step y).1.symm.trans (congrArg Subtype.val e))
  have hl : minimalPeriod t y ≤ q.natDegree := by
    refine minimalPeriod_le_card.trans ?_
    rw [Fintype.card_coe,← he]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' P)
  by_contra bad
  have hsmall := hl.trans (not_lt.mp bad)
  apply h4
  apply isPeriodicPt_iff_minimalPeriod_dvd.mpr
  have dvd := h8.minimalPeriod_dvd
  generalize minimalPeriod t y = m at dvd hsmall ⊢
  have help : ∀ c : Fin 5, c.val ∣ 8 → c.val ∣ 4 := by decide +kernel
  exact help ⟨m,by omega⟩ dvd

end

theorem irreducible_int : Irreducible (g b) := by
  have hn : g b ≠ 1 := by
    intro h
    have he := degree b
    rw [h,natDegree_one] at he
    omega
  rw [(monic b).irreducible_iff_lt_natDegree_lt hn]
  intro q hq hs hd
  rw [Finset.mem_Ioc,degree] at hs
  exact (not_lt.mpr hs.2) (large_factor (E := AlgebraicClosure (ZMod 5)) b q hq hs.1 hd)

def rational : ℚ[X] := (g b).map (Int.castRingHom ℚ)

theorem irreducible : Irreducible (rational b) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (monic b).isPrimitive).mp (irreducible_int b)

instance : Fact (Irreducible (rational b)) := ⟨irreducible b⟩

abbrev K := AdjoinRoot (rational b)

theorem degree_eight : Module.finrank ℚ (K b) = 8 := by
  have he : Module.finrank ℚ (K b) = (rational b).natDegree :=
    finrank_quotient_span_eq_natDegree (f := rational b)
  exact he.trans (((monic b).natDegree_map _).trans (degree b))

scoped instance finiteK : FiniteDimensional ℚ (K b) :=
  .of_finrank_pos (by rw [degree_eight]; decide)

end Gross.Twin
