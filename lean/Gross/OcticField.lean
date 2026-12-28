import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! An independent irreducibility check at three. The fourth
Frobenius sends every root to its negative. -/

noncomputable section
namespace Gross.OcticField

open Polynomial Function
open scoped Classical
set_option autoImplicit false

def g : ℤ[X] := X^8 + C 9 * X^6 + C 27 * X^4 + C 31 * X^2 + C 11

lemma monic : g.Monic := by unfold g; monicity!
lemma degree : g.natDegree = 8 := by unfold g; compute_degree!

variable {E : Type} [Field E]

lemma root_eq (x : E) : (g.map (Int.castRingHom E)).IsRoot x ↔
    x^8 + 9*x^6 + 27*x^4 + 31*x^2 + 11 = 0 := by
  simp [IsRoot,g]

section
variable [CharP E 3]

lemma fourth (x : E) (h : (g.map (Int.castRingHom E)).IsRoot x) :
    (frobenius E 3) ((frobenius E 3) ((frobenius E 3) ((frobenius E 3) x))) = -x ∧
      -x ≠ x := by
  have hc : (3:E) = 0 := CharP.cast_eq_zero E 3
  have hm := (root_eq x).mp h
  have he : x^8 = 1-x^2 := by
    linear_combination hm - (3*x^6 + 9*x^4 + 10*x^2 + 4)*hc
  have hn : x ≠ 0 := by
    intro hz
    simp [hz] at he
  let f := frobenius E 3
  have h9 : f (f x) = x - f x := by
    change (x^3)^3 = x-x^3
    linear_combination x*he
  constructor
  · change f (f (f (f x))) = -x
    rw [h9,map_sub,map_sub,h9,map_sub,h9]
    linear_combination (x-f x)*hc
  · intro hx
    have hzero : x = 0 := by linear_combination hx + x*hc
    exact hn hzero

lemma stable (q : ℤ[X]) (x : E) (h : (q.map (Int.castRingHom E)).IsRoot x) :
    (q.map (Int.castRingHom E)).IsRoot (frobenius E 3 x) := by
  let f := frobenius E 3
  let i := Int.castRingHom E
  have eq : f.comp i = i := Subsingleton.elim _ _
  change (q.map i).eval (f x) = 0
  have hh : (q.map i).eval x = 0 := h
  conv_lhs => rw [← eq,← Polynomial.map_map,eval_map,eval₂_hom]
  rw [hh,map_zero]

lemma large_factor {E : Type} [Field E] [CharP E 3] [IsAlgClosed E] (q : ℤ[X]) (hm : q.Monic) (hp : 0 < q.natDegree)
    (hd : q ∣ g) : 4 < q.natDegree := by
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
  let t : S → S := fun y => ⟨frobenius E 3 y.val,(hs _).mpr (stable q _ ((hs _).mp y.2))⟩
  have step (y : S) : (t^[4] y).val = -y.val ∧ -y.val ≠ y.val :=
    fourth y.val (Polynomial.IsRoot.dvd ((hs _).mp y.2) (Polynomial.map_dvd i hd))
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

theorem irreducible_int : Irreducible g := by
  have hn : g ≠ 1 := fun h => by have he := degree; rw [h,natDegree_one] at he; omega
  rw [monic.irreducible_iff_lt_natDegree_lt hn]
  intro q hq hs hd
  rw [Finset.mem_Ioc,degree] at hs
  exact (not_lt.mpr hs.2) (large_factor (E := AlgebraicClosure (ZMod 3)) q hq hs.1 hd)

def rational : ℚ[X] := g.map (Int.castRingHom ℚ)

theorem irreducible : Irreducible rational :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast monic.isPrimitive).mp irreducible_int

instance : Fact (Irreducible rational) := ⟨irreducible⟩

abbrev FieldK := AdjoinRoot rational

theorem degree_eight : Module.finrank ℚ FieldK = 8 := by
  have he : Module.finrank ℚ FieldK = rational.natDegree :=
    finrank_quotient_span_eq_natDegree (f := rational)
  exact he.trans ((monic.natDegree_map _).trans degree)

end Gross.OcticField
