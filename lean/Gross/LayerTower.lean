import Gross.LayerTables

/-! Compatibility of the two reductions. The natural index n
corresponds to layer n + 1, so the coefficient ring is never zero. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin
open PadicInt

abbrev Coeff (n : ℕ) := ZMod (101^(n+1))

def red : ResidueMap Twin.Zp F where
  hom := toZMod
  lift h := PadicInt.isUnit_iff.mpr (LocalSquare.residue_unit h)

def atLevel (n : ℕ) : Twin.Zp →+* Coeff n := toZModPow (n+1)

def reduce (n : ℕ) : Coeff n →+* F :=
  ZMod.castHom (dvd_pow_self 101 (Nat.succ_ne_zero n)) F

lemma compatible (n : ℕ) (x : Twin.Zp) :
    reduce n (atLevel n x) = red.hom x := by
  let a := (atLevel n x).val
  have h : x-a ∈ RingHom.ker (atLevel n) := by
    rw [RingHom.mem_ker,map_sub,map_natCast]
    exact sub_eq_zero.mpr (ZMod.natCast_zmod_val (atLevel n x)).symm
  rw [atLevel,ker_toZModPow,Ideal.mem_span_singleton] at h
  have h' : x-a ∈ RingHom.ker (toZMod : Twin.Zp →+* F) := by
    rw [ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton]
    exact (dvd_pow_self _ (Nat.succ_ne_zero n)).trans h
  rw [RingHom.mem_ker,map_sub,map_natCast,sub_eq_zero] at h'
  have e : (a : Coeff n) = atLevel n x := ZMod.natCast_zmod_val _
  exact ((congrArg (reduce n) e.symm).trans (map_natCast _ a)).trans h'.symm

def atPrime (n : ℕ) : ResidueMap (Coeff n) F where
  hom := reduce n
  lift := by
    intro u h
    obtain ⟨x,rfl⟩ := ZMod.ringHom_surjective (atLevel n) u
    rw [compatible] at h
    exact (red.lift h).map _

lemma Fits.change {M : M4 Twin.Zp} {B : Data M} {s : Bool}
    (h : Fits red s B) (n : ℕ) : Fits (atPrime n) s (B.map (atLevel n)) := by
  constructor
  · funext i
    exact (compatible n (B.A i)).trans (congrFun h.1 i)
  · funext i
    exact (compatible n (B.D i)).trans (congrFun h.2 i)

lemma image_root {M : M4 Twin.Zp} {B : Data M} {z : Twin.Zp}
    (h : B.pol z = 0) (n : ℕ) : (B.map (atLevel n)).pol (atLevel n z) = 0 := by
  rw [← map_pol,h,map_zero]

end Gross.Layer
