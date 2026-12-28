import Gross.Certificates
import Gross.Quadratic
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms

/-! From the two residue tables to the square classes in the local fields.
Only the four entries of the transformed endomorphism are needed here. -/

noncomputable section
namespace Gross
namespace LocalSquare

open PadicInt Polynomial OcticData
open scoped Classical
set_option autoImplicit false

variable {p : ℕ} [Fact p.Prime]

lemma residue_zero (x : ℤ_[p]) : toZMod x = 0 ↔ ‖x‖ < 1 := by
  rw [← RingHom.mem_ker,PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,
    Ideal.mem_span_singleton,PadicInt.norm_lt_one_iff_dvd]

lemma residue_unit {x : ℤ_[p]} (hx : toZMod x ≠ 0) : ‖x‖ = 1 :=
  le_antisymm (norm_le_one x) (not_lt.mp (fun h => hx ((residue_zero x).mpr h)))

theorem necessary (d : ℤ_[p]) (h : ∃ w : ℚ_[p], w^2 = d) :
    ∃ w : ZMod p, w^2 = toZMod d := by
  obtain ⟨w,hw⟩ := h
  have he : ‖w‖^2 ≤ 1 := by
    rw [← norm_pow,hw]
    exact norm_le_one d
  let z : ℤ_[p] := ⟨w,by nlinarith⟩
  have hz : z^2 = d := Subtype.ext hw
  exact ⟨toZMod z,by rw [← map_pow,hz]⟩

theorem sufficient (d a : ℤ_[p]) (h : (toZMod a)^2 = toZMod d)
    (h' : 2*toZMod a ≠ 0) :
    ∃ z : ℤ_[p], z^2 = d ∧ toZMod z = toZMod a := by
  let f : Polynomial ℤ_[p] := X^2 - C d
  have he (t : ℤ_[p]) : f.aeval t = t^2 - d := by simp [f]
  have hd : f.derivative.aeval a = 2*a := by simp [f,derivative_pow]
  have hu : ‖f.derivative.aeval a‖ = 1 := by
    rw [hd]
    apply residue_unit
    have h2 : toZMod (2:ℤ_[p]) = 2 := map_natCast _ 2
    rw [map_mul,h2]
    exact h'
  have hn : ‖f.aeval a‖ < ‖f.derivative.aeval a‖^2 := by
    rw [hu,one_pow,he,← residue_zero,map_sub,map_pow,h,sub_self]
  obtain ⟨z,hz,hza,_⟩ := hensels_lemma hn
  rw [he,sub_eq_zero] at hz
  rw [hu,← residue_zero,map_sub,sub_eq_zero] at hza
  exact ⟨z,hz,hza⟩

/-- Four integral lifts of a residue table in a chosen basis. -/
def Matches (T : Binary ℚ_[p]) (D : Table) : Prop :=
  ∃ a b c d : ℤ_[p],
    T = ⟨a,b,c,d⟩ ∧
    toZMod a = D.T.1.1 ∧ toZMod b = D.T.1.2 ∧
    toZMod c = D.T.2.1 ∧ toZMod d = D.T.2.2

lemma reduced {T : Binary ℚ_[p]} {D : Table} (h : Matches T D)
    (hb : (D.T.1.2 : ZMod p) ≠ 0) :
    T.b ≠ 0 ∧ ∃ δ : ℤ_[p], T.disc = δ ∧
    toZMod δ = (D.T.1.1-D.T.2.2 : ZMod p)^2 + 4*D.T.1.2*D.T.2.1 := by
  obtain ⟨a,b,c,d,rfl,ha,hb',hc,hd⟩ := h
  have hne : b ≠ 0 := by
    intro e
    exact hb (hb'.symm.trans (by rw [e,map_zero]))
  refine ⟨PadicInt.coe_ne_zero.mpr hne,(a-d)^2+4*b*c,?_,?_⟩
  · have h4 : ((4:ℤ_[p]) : ℚ_[p]) = 4 := PadicInt.coe_natCast 4
    simp [Binary.disc,h4]
  · have h4 : toZMod (4:ℤ_[p]) = 4 := map_natCast _ 4
    rw [map_add,map_pow,map_sub,map_mul,map_mul,ha,hb',hc,hd,h4]

local instance primeSmall : Fact (Nat.Prime 509) := ⟨prime509⟩
local instance primeLarge : Fact (Nat.Prime 1619) := ⟨prime1619⟩

theorem at_small {T : Binary ℚ_[509]} (h : Matches T at509) :
    T.b ≠ 0 ∧ ¬ ∃ w : ℚ_[509], w^2 = T.disc := by
  obtain ⟨hb,δ,he,hr⟩ := reduced h (by decide +kernel)
  have hd : toZMod δ = 212 := hr.trans (by decide +kernel)
  refine ⟨hb,?_⟩
  rw [he]
  intro hw
  obtain ⟨w,hs⟩ := necessary δ hw
  exact no_root509 ⟨w,hs.trans hd⟩

theorem at_large {T : Binary ℚ_[1619]} (h : Matches T at1619) :
    T.b ≠ 0 ∧ T.disc ≠ 0 ∧ ∃ w : ℚ_[1619], w^2 = T.disc := by
  obtain ⟨hb,δ,he,hr⟩ := reduced h (by decide +kernel)
  have hd : toZMod δ = 514 := hr.trans (by decide +kernel)
  have hn : δ ≠ 0 := by
    intro e
    rw [e,map_zero] at hd
    exact (by decide +kernel : (0 : ZMod 1619) ≠ 514) hd
  have ha : toZMod (335 : ℤ_[1619]) = 335 := map_natCast _ 335
  obtain ⟨w,hw,_⟩ := sufficient δ 335 (by rw [ha,hd]; exact root1619.1)
    (by rw [ha]; exact root1619.2)
  exact ⟨hb,he ▸ PadicInt.coe_ne_zero.mpr hn,(w:ℚ_[1619]),
    (PadicInt.coe_pow w 2).symm.trans ((congrArg (fun t : ℤ_[1619] => (t:ℚ_[1619])) hw).trans he.symm)⟩

end LocalSquare
end Gross
