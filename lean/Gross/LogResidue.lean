import Gross.Fermat
import Gross.SquareClass
import Mathlib.Algebra.Ring.GeomSum

/-! From a lift modulo the (k+2)-th power to the residue of a scaled
logarithm, allowing any valuation between zero and k. -/

noncomputable section
namespace Gross.Residue

open PadicInt OcticData
set_option autoImplicit false

/-- Two integer identities. The powers at the large exponent use
only the small representative of the unit part. -/
def checkPart (p : ℕ) (m : ℤ) (v : ℕ) (r : ℤ) (k : ℕ := 2) : Bool :=
  let b := (m / (p:ℤ)^v % (p:ℤ)^2).toNat
  let a : ℤ := (b^(p-1) : ℕ)
  decide (v ≤ k ∧
    m = (p:ℤ)^v * ((b:ℤ) + (p:ℤ)^2 * (m / (p:ℤ)^v / (p:ℤ)^2)) ∧
    (b : ZMod p) ≠ 0 ∧
    a = 1 + (p:ℤ)*r + (p:ℤ)^2 * (a / (p:ℤ)^2))

variable {p : ℕ} [hp : Fact p.Prime]

variable {k : ℕ}

def Approx (u : ℤ_[p]) (n : ℤ) (k : ℕ := 2) : Prop :=
  ∃ a : ℤ_[p], u = n + (p:ℤ_[p])^(k+2) * a

def value (g : List ℤ) (t : ℤ_[p]) : ℤ_[p] :=
  g.foldr (fun a x => (a:ℤ_[p])+t*x) 0

lemma Approx.neg {x : ℤ_[p]} {n : ℤ} (h : Approx x n k) : Approx (-x) (-n) k := by
  obtain ⟨a,rfl⟩ := h
  refine ⟨-a,?_⟩
  push_cast
  ring

lemma Approx.step {x y : ℤ_[p]} {n m : ℤ} (h : Approx x n k) (g : Approx y m k) (c : ℤ) :
    Approx ((c:ℤ_[p])+x*y) (c+n*m) k := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := g
  refine ⟨(n:ℤ_[p])*b+a*(m:ℤ_[p])+(p:ℤ_[p])^(k+2)*a*b,?_⟩
  push_cast
  ring

lemma Approx.eval {x : ℤ_[p]} {n : ℤ} (h : Approx x n k) (g : List ℤ) :
    Approx (value g x) (poly g n) k := by
  induction g with
  | nil => exact ⟨0,by simp [value,poly]⟩
  | cons c g ih => exact h.step ih c

def Reduces (x : ℚ_[p]) (r : ZMod p) : Prop :=
  ∃ a : ℤ_[p], (a : ℚ_[p]) = x ∧ toZMod a = r

lemma Reduces.sub {x y : ℚ_[p]} {r s : ZMod p} (h : Reduces x r) (k : Reduces y s) :
    Reduces (x-y) (r-s) := by
  obtain ⟨a,rfl,rfl⟩ := h
  obtain ⟨b,rfl,rfl⟩ := k
  exact ⟨a-b,rfl,map_sub _ _ _⟩

lemma Reduces.div {x : ℚ_[p]} {r : ZMod p} {h : ℕ}
    (hr : Reduces x ((h:ZMod p)*r)) (hn : (h : ZMod p) ≠ 0) :
    Reduces (x/(h:ℚ_[p])) r := by
  obtain ⟨a,rfl,ha⟩ := hr
  have hu : IsUnit (h : ℤ_[p]) := PadicInt.isUnit_iff.mpr
    (LocalSquare.residue_unit (by rwa [map_natCast]))
  obtain ⟨b,hb⟩ := (show (h:ℤ_[p]) ∣ a from hu.dvd)
  refine ⟨b,?_,?_⟩
  · have hh : (h:ℚ_[p]) ≠ 0 := coe_ne_zero.mpr hu.ne_zero
    rw [hb,coe_mul,coe_natCast,mul_div_cancel_left₀ _ hh]
  · rw [hb,map_mul,map_natCast] at ha
    exact mul_left_cancel₀ hn ha

lemma unit_part {m r : ℤ} {v : ℕ} {x : ℤ_[p]} (hx : Approx x m k)
    (h : checkPart p m v r k = true) :
    ∃ u : ℤ_[p], IsUnit u ∧ x = (p : ℤ_[p])^v * u ∧
      ∃ b : ℤ_[p], u^(p-1) = 1 + (p:ℤ_[p])*r + (p:ℤ_[p])^2*b := by
  unfold checkPart at h
  dsimp only at h
  obtain ⟨hv,hm,hn,ha⟩ := of_decide_eq_true h
  let b := (m / (p:ℤ)^v % (p:ℤ)^2).toNat
  let a : ℤ := (b^(p-1) : ℕ)
  let c := m / (p:ℤ)^v / (p:ℤ)^2
  have ht : (m:ℤ_[p]) = (p : ℤ_[p])^v * ((b:ℤ_[p]) + (p:ℤ_[p])^2 * c) := by
    have eq : m = (p:ℤ)^v * ((b:ℤ) + (p:ℤ)^2 * c) := hm
    have he := congrArg ((↑) : ℤ → ℤ_[p]) eq
    push_cast at he
    exact he
  have hb : (b:ℤ_[p])^(p-1) = 1 + (p:ℤ_[p])*r + (p:ℤ_[p])^2*(a/(p:ℤ)^2 : ℤ) := by
    have eq : ((b^(p-1) : ℕ):ℤ) = 1 + (p:ℤ)*r + (p:ℤ)^2*(a/(p:ℤ)^2) := ha
    have he := congrArg ((↑) : ℤ → ℤ_[p]) eq
    push_cast at he
    exact he
  obtain ⟨w,hw⟩ := hx
  let z := (c:ℤ_[p])+(p:ℤ_[p])^(k-v)*w
  let u := (b:ℤ_[p])+(p:ℤ_[p])^2*z
  refine ⟨u,?_,?_,?_⟩
  · apply PadicInt.isUnit_iff.mpr
    apply LocalSquare.residue_unit
    simpa [u] using (show (b : ZMod p) ≠ 0 from hn)
  · have he : (p:ℤ_[p])^(k+2) = (p:ℤ_[p])^v*(p:ℤ_[p])^2*(p:ℤ_[p])^(k-v) := by
      rw [← pow_add,← pow_add,show v+2+(k-v) = k+2 by omega]
    rw [hw,ht,he]
    unfold u z
    ring
  · have hd : (p:ℤ_[p])^2 ∣ u-b := ⟨z,by simp [u]⟩
    obtain ⟨t,ht'⟩ := hd.trans (sub_dvd_pow_sub_pow u (b:ℤ_[p]) (p-1))
    refine ⟨(a/(p:ℤ)^2 : ℤ)+t,?_⟩
    rw [sub_eq_iff_eq_add.mp ht',hb]
    ring

def scaled (L : Normalized p) (x : ℤ_[p]) : ℚ_[p] :=
  (((p:ℚ_[p])-1)/p) * L.value x

theorem correct (L : Normalized p) (hp3 : 3 ≤ p)
    {m r : ℤ} {v : ℕ} {x : ℤ_[p]} (hx : Approx x m k)
    (h : checkPart p m v r k = true) : Reduces (scaled L x) (r:ZMod p) := by
  obtain ⟨u,hu,hx',b,hb⟩ := unit_part hx h
  have hn : (p:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have he : scaled L x = scaled L u := by
    rw [scaled,scaled,hx',coe_mul,coe_pow,coe_natCast,L.mul _ _ (pow_ne_zero _ hn)
      (coe_ne_zero.mpr hu.ne_zero),L.power hn,L.at_p,mul_zero,zero_add]
  have hz : ((u:ℚ_[p])^(p-1)-1)/p = (r:ℚ_[p]) + p*(b:ℚ_[p]) := by
    have hb' := congrArg ((↑) : ℤ_[p] → ℚ_[p]) hb
    simp only [coe_pow,coe_add,coe_mul,coe_one,coe_natCast,coe_intCast] at hb'
    rw [hb',div_eq_iff hn]
    ring
  have hs := L.fermat hp3 u hu
  rw [hz] at hs
  let y : ℤ_[p] := ⟨scaled L u - (r+p*(b:ℚ_[p])),hs.le⟩
  have hy : toZMod y = 0 := (LocalSquare.residue_zero y).mpr hs
  refine ⟨y+((r:ℤ_[p])+p*b),?_,?_⟩
  · rw [he,coe_add,coe_add,coe_mul,coe_intCast,coe_natCast]
    exact sub_add_cancel _ _
  · simp [hy]

end Gross.Residue
