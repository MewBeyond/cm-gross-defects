import Gross.AtLifts

/-! Each of the specified simple residue roots determines one local
root. The precision for the unit part comes from a difference quotient. -/

noncomputable section
namespace Gross.Residue

open PadicInt Polynomial OcticData
set_option autoImplicit false

section
variable {K : Type} [CommRing K]

def octic (x : K) := x^8 + 9*x^6 + 27*x^4 + 31*x^2 + 11

def deriv (x : K) := 8*x^7 + 54*x^5 + 108*x^3 + 62*x

def quotient (x y : K) :=
  (x+y) * ((x^2+y^2)*(x^4+y^4) + 9*(x^4+x^2*y^2+y^4) + 27*(x^2+y^2) + 31)

lemma diff (x y : K) : octic x - octic y = quotient x y * (x-y) := by
  unfold octic quotient
  ring

lemma diagonal (x : K) : quotient x x = deriv x := by
  unfold quotient deriv
  ring

end

def CheckedRoots (p : ℕ) (d : Table) : Prop :=
  ∀ i, let a := gen d i
       (a.lift : ZMod p) = a.root ∧ octic (a.root:ZMod p) = 0 ∧
       deriv (a.root:ZMod p) ≠ 0 ∧
       octic a.lift = (p:ℤ)^4 * (octic a.lift / (p:ℤ)^4)

set_option maxRecDepth 16000 in
theorem checked509 : CheckedRoots 509 at509 := by unfold CheckedRoots; decide +kernel

set_option maxRecDepth 16000 in
theorem checked1619 : CheckedRoots 1619 at1619 := by unfold CheckedRoots; decide +kernel

variable {p : ℕ} [Fact p.Prime] {d : Table}

def Roots (d : Table) (β : Four → ℤ_[p]) : Prop :=
  ∀ i, octic (β i) = 0 ∧ toZMod (β i) = ((gen d i).root:ZMod p)

lemma transfer (x : ℤ_[p]) :
    toZMod (octic x) = octic (toZMod x) ∧ toZMod (deriv x) = deriv (toZMod x) := by
  simp [octic,deriv,map_ofNat]

lemma slope_unit {x y : ℤ_[p]} {a : ZMod p} (hx : toZMod x = a)
    (hy : toZMod y = a) (h : deriv a ≠ 0) : IsUnit (quotient x y) := by
  apply PadicInt.isUnit_iff.mpr
  apply LocalSquare.residue_unit
  rw [show toZMod (quotient x y) = quotient (toZMod x) (toZMod y) by simp [quotient,map_ofNat],
    hx,hy,diagonal]
  exact h

lemma root (a : ℤ) (h₀ : octic (a:ZMod p) = 0) (h₁ : deriv (a:ZMod p) ≠ 0) :
    ∃ x : ℤ_[p], octic x = 0 ∧ toZMod x = a := by
  let f : Polynomial ℤ_[p] := X^8 + C 9 * X^6 + C 27 * X^4 + C 31 * X^2 + C 11
  have he (x : ℤ_[p]) : f.aeval x = octic x := by simp [f,octic]
  have hd (x : ℤ_[p]) : f.derivative.aeval x = deriv x := by
    simp [f,deriv,derivative_pow]
    ring
  have hn : ‖f.derivative.aeval (a:ℤ_[p])‖ = 1 := by
    rw [hd]
    apply LocalSquare.residue_unit
    rwa [(transfer _).2,map_intCast]
  have hh : ‖f.aeval (a:ℤ_[p])‖ < ‖f.derivative.aeval (a:ℤ_[p])‖^2 := by
    rwa [hn,one_pow,he,← LocalSquare.residue_zero,(transfer _).1,map_intCast]
  obtain ⟨x,hx,hxa,_⟩ := hensels_lemma hh
  rw [he] at hx
  rw [hn,← LocalSquare.residue_zero,map_sub,map_intCast,sub_eq_zero] at hxa
  exact ⟨x,hx,hxa⟩

theorem unique (h : CheckedRoots p d) : ∃! β : Four → ℤ_[p], Roots d β := by
  choose β hb using fun i => root (gen d i).root (h i).2.1 (h i).2.2.1
  refine ⟨β,hb,fun x hx => funext fun i => ?_⟩
  have hu := slope_unit (hx i).2 (hb i).2 (h i).2.2.1
  have he := diff (x i) (β i)
  rw [(hx i).1,(hb i).1,sub_zero] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he.symm).resolve_left hu.ne_zero)

theorem precision (h : CheckedRoots p d) {β : Four → ℤ_[p]} (hb : Roots d β) :
    At d β := by
  intro i
  let a := gen d i
  let y : ℤ_[p] := a.lift
  have hy : toZMod y = (a.root:ZMod p) := by
    rw [show y = (a.lift:ℤ_[p]) from rfl,map_intCast]
    exact (h i).1
  have hu := slope_unit (hb i).2 hy (h i).2.2.1
  have hd : (p:ℤ_[p])^4 ∣ octic y := by
    refine ⟨(octic a.lift / (p:ℤ)^4:ℤ),?_⟩
    have he := congrArg ((↑) : ℤ → ℤ_[p]) (h i).2.2.2
    unfold octic at he
    push_cast at he
    exact he
  have hv : (p:ℤ_[p])^4 ∣ β i-y := by
    rw [← hu.dvd_mul_left,← diff,(hb i).1,zero_sub]
    exact dvd_neg.mpr hd
  obtain ⟨t,ht⟩ := hv
  exact ⟨t,(sub_eq_iff_eq_add'.mp ht)⟩

def points (h : CheckedRoots p d) : Four → ℤ_[p] := (unique h).exists.choose

lemma points_spec (h : CheckedRoots p d) : Roots d (points h) :=
  (unique h).exists.choose_spec

open Frame

theorem from_roots (L : Normalized p) (hp : 3 ≤ p)
    (hc : CheckedRoots p d) (hv : Verified p d) (hf : Certified p d) :
    let β := points hc
    let A := (raw L d β).mulVecLin
    UnitMatches d (units L β).mulVecLin ∧ Function.Injective A ∧
    ∃ (B : Blocks (localPair A)) (T : Binary ℚ_[p]),
      B.transv.toLinearMap = T.linear ∧ LocalSquare.Matches T d := by
  have ht := precision hc (points_spec hc)
  refine ⟨plus L d _ hp hv ht,?_⟩
  obtain ⟨M,hm,he⟩ := minus L d _ hp hv ht
  rw [← he]
  exact certified_chart M d hf hm

end Gross.Residue
