import Gross.LayerBound
import Gross.LayerCount
import Gross.TwinDiagonal

/-! The reductions of the two integral logarithm matrices. The count
is on equivalence classes of primitive characters under unit scaling. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin

abbrev reduction (M : M4 Twin.Zp) (n : ℕ) := (atLevel n).mapMatrix M

variable {R : Type} [CommRing R] {M : M4 R}

def orbit (x : Point R) : Set (Point R) := {y | ∃ c : R, IsUnit c ∧ y = c • x}

lemma same_orbit {x : Point R} {u : R} (hu : IsUnit u) :
    orbit (u • x) = orbit x := by
  obtain ⟨v,rfl⟩ := hu
  ext y
  constructor
  · rintro ⟨c,hc,rfl⟩
    exact ⟨c*v,hc.mul v.isUnit, (MulAction.mul_smul _ _ _).symm⟩
  · rintro ⟨c,hc,rfl⟩
    refine ⟨c*↑v⁻¹,hc.mul v⁻¹.isUnit,?_⟩
    rw [smul_smul,mul_assoc,Units.inv_mul,mul_one]

abbrev Winners (M : M4 R) :=
  {S : Set (Point R) // ∃ x, Primitive x ∧ Nat.card (CoinDual M x) = Nat.card R ∧ S = orbit x}

section

variable {k : Type} [CommRing k] [Nontrivial k] [Finite R] [IsAddCyclic R]
  (ρ : ResidueMap R k) (B : Data M)

include ρ B in
theorem classes (hd : IsUnit (pf 0 1 B.D)) :
    Nat.card (Winners M) = Nat.card (Hits M) := by
  let f : Hits M → Winners M := fun ⟨x,h,hx⟩ => by
    have hu : Primitive x := Or.inr ⟨i₀,h.symm ▸ isUnit_one⟩
    exact ⟨orbit x,x,hu,(order ρ B hd hu).2.2.mpr hx,rfl⟩
  refine (Nat.card_congr (Equiv.ofBijective f ⟨?_,?_⟩)).symm
  · rintro ⟨x,hx,_⟩ ⟨y,hy,_⟩ h
    have e : orbit x = orbit y := congrArg Subtype.val h
    have hmem : x ∈ orbit y := e ▸ (show x ∈ orbit x from ⟨1,isUnit_one,(one_smul _ _).symm⟩)
    obtain ⟨c,_,hc⟩ := hmem
    have e' : c = 1 := by
      have hr : x.2 i₀ = c * y.2 i₀ := congrArg (fun z : Point R => z.2 i₀) hc
      rw [hx,hy,mul_one] at hr
      exact hr.symm
    rw [e',one_smul] at hc
    exact Subtype.ext hc
  · rintro ⟨S,x,hu,hw,rfl⟩
    obtain ⟨c,⟨hc,h₀,hm⟩,_⟩ := representative B ((order ρ B hd hu).2.2.mp hw)
    exact ⟨⟨c • x,h₀,hm⟩,Subtype.ext (same_orbit hc)⟩

end

theorem card_coeff (n : ℕ) : Nat.card (Coeff n) = 101^(n+1) := by
  rw [Nat.card_eq_fintype_card,ZMod.card]

theorem first :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
      ∀ (n : ℕ) (x : Point (Coeff n)), Primitive x →
        Subsingleton (CoinDual (reduction M n) x) := by
  obtain ⟨N,hn,he⟩ := Twin.lower false (LogLimit.normalized 101)
  obtain ⟨B,h⟩ := Data.exists_lift red false N hn
  refine ⟨N,he,fun n _ hx => ?_⟩
  exact trivial_quotient (atPrime n) (B.map (atLevel n)) (h.change n).leading
    (h.change n).absent hx

theorem second :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
      ∀ (n : ℕ), (∀ x : Point (Coeff n), Primitive x →
        IsAddCyclic (CoinDual (reduction M n) x) ∧
        Nat.card (CoinDual (reduction M n) x) ≤ 101^(n+1)) ∧
        Nat.card (Winners (reduction M n)) = 196*101^n := by
  obtain ⟨N,hn,he⟩ := Twin.lower true (LogLimit.normalized 101)
  obtain ⟨B,h⟩ := Data.exists_lift red true N hn
  refine ⟨N,he,fun n => ⟨fun x hx => ?_,?_⟩⟩
  · obtain ⟨hc,ho,_⟩ := order (atPrime n) (B.map (atLevel n)) (h.change n).leading hx
    exact ⟨hc,ho.trans_eq (card_coeff n)⟩
  · exact (classes (atPrime n) (B.map (atLevel n))
      (h.change n).leading).trans (count_lifts B h n)

end Gross.Layer
