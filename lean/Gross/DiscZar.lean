import Gross.DiscPlane

/-! A nonconstructible pullback from two integral residue charts.
The parameter map and its linear chart identifications are inputs. -/

noncomputable section
namespace Gross.Disc

open Function Slice PadicInt
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 5500

variable {V I : Type} [NormedAddCommGroup V] [NormedSpace ℚ_[233] V]
  [FiniteDimensional ℚ_[233] V] [Fintype I]

def HasChart (L : I → V →ₗ[ℚ_[233]] ℚ_[233] × ℚ_[233]) (x : V)
    (R : Coeff (ZMod 233)) : Prop :=
  ∃ C, Split L x C ∧ ∃ A : Coeff ℤ_[233],
    applyMap A toZMod = R ∧ Nonempty (Frame L C (applyMap A (incl 233)))

variable {L : I → V →ₗ[ℚ_[233]] ℚ_[233] × ℚ_[233]} {x : V}

theorem hits (hs : Separates L) (hx : x ≠ 0) (h : HasChart L x (good (ZMod 233))) :
    x ∈ closure {v | v ≠ 0 ∧ 2 ≤ defect L v} := by
  obtain ⟨C,hc,A,hA,⟨b⟩⟩ := h
  obtain ⟨w,hw⟩ := good_disc A hA
  exact (test hs hx hc).mpr (to_plane b hw)

theorem misses (hs : Separates L) (hx : x ≠ 0) (h : HasChart L x (bad (ZMod 233))) :
    x ∉ closure {v | v ≠ 0 ∧ 2 ≤ defect L v} := by
  obtain ⟨C,hc,A,hA,⟨b⟩⟩ := h
  exact fun he => bad_disc A hA (from_plane b ((test hs hx hc).mp he))

def rep (a : ℤ_[233]) (n : ℕ) : ℤ_[233] := 233*n + a

lemma reduced_rep (a : ℤ_[233]) (n : ℕ) : toZMod (rep a n) = toZMod a := by
  rw [rep,map_add,map_mul]
  have ha : toZMod (233:ℤ_[233]) = (233:ZMod 233) := map_natCast _ 233
  rw [ha,show (233:ZMod 233) = 0 from by decide +kernel,zero_mul,zero_add]

lemma inj_rep (a : ℤ_[233]) : Injective (fun n => incl 233 (rep a n)) := by
  intro n m h
  have hr : rep a n = rep a m := Subtype.ext h
  have he : (n:ℤ_[233]) = (m:ℤ_[233]) :=
    mul_left_cancel₀ (by norm_num : (233:ℤ_[233]) ≠ 0) (add_right_cancel hr)
  exact Nat.cast_injective he

/-- A Boolean combination of univariate polynomial zero sets cannot
distinguish the two discs in the second level closure. -/
theorem two_discs (hs : Separates L) (z : ℚ_[233] → V)
    (hx : ∀ t, z t ≠ 0)
    (h0 : ∀ t : ℤ_[233], toZMod t = 0 → HasChart L (z (incl 233 t)) (good (ZMod 233)))
    (h1 : ∀ t : ℤ_[233], toZMod t = 1 → HasChart L (z (incl 233 t)) (bad (ZMod 233))) :
    ¬ Test ℚ_[233] {t | z t ∈ closure {v | v ≠ 0 ∧ 2 ≤ defect L v}} := by
  apply Slice.obstruction (inj_rep 0) (inj_rep 1)
  · exact fun n => hits hs (hx _) (h0 _ ((reduced_rep 0 n).trans (map_zero _)))
  exact fun n => misses hs (hx _) (h1 _ ((reduced_rep 1 n).trans (map_one _)))

end Gross.Disc
