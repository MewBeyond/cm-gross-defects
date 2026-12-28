import Gross.NormFirstLayer
import Gross.LayerArithmetic

/-! Counting the kernels with smallest possible index. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

abbrev AtDegree (M : M4 R) (d : ℕ) :=
  {N : Submodule R (Point R) // fails M N ∧ fieldDegree N = d}

def least (M : M4 R) (degree howMany : ℕ) :=
  (∀ N, fails M N → degree ≤ fieldDegree N) ∧ Nat.card (AtDegree M degree) = howMany

theorem minimal [Finite R] {U : Type} (C : U → Submodule R (Point R))
    (hi : Injective C) {d : ℕ} (hd : ∀ u, fieldDegree (C u) = d)
    (ht : ∀ N, fails M N ↔ ∃ u, N ≤ C u) :
    least M d (Nat.card U) := by
  let f : U → AtDegree M d := fun u => ⟨C u,(ht _).mpr ⟨u,le_rfl⟩,hd u⟩
  constructor
  · intro N h
    obtain ⟨u,hu⟩ := (ht N).mp h
    exact (hd u).symm.trans_le (compare hu).1
  · symm
    apply Nat.card_congr
    refine Equiv.ofBijective f ⟨fun _ _ h => hi (congrArg Subtype.val h),?_⟩
    rintro ⟨N,h,hn⟩
    obtain ⟨u,hu⟩ := (ht N).mp h
    exact ⟨u,Subtype.ext ((compare hu).2 (by rw [hd,hn])).symm⟩

theorem minimum_first :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
      ∀ n, least (reduction M n) (101^4) 1 := by
  obtain ⟨D,hd,he⟩ := Twin.lower false (LogLimit.normalized 101)
  obtain ⟨B,h⟩ := Data.exists_lift red false D hd
  refine ⟨D,he,fun n => ?_⟩
  let C := fun _ : Unit => largeCut (n := n) (k := 1) (by omega)
  conv =>
    arg 3
    rw [← show Nat.card Unit = 1 from by rw [Nat.card_eq_fintype_card]; decide]
  apply minimal C (fun _ _ _ => Subsingleton.elim _ _) (fun _ => large_degree _)
  intro N
  rw [first_test _ N (h.change n)]
  exact ⟨fun hh => ⟨(),hh⟩,fun ⟨_,hh⟩ => hh⟩

theorem minimum_second :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
      ∀ n, least (reduction M n) (101^2) 2 := by
  obtain ⟨D,hd,he⟩ := Twin.lower true (LogLimit.normalized 101)
  obtain ⟨B,h⟩ := Data.exists_lift red true D hd
  choose z hz hm using lift_roots B h
  refine ⟨D,he,fun n => ?_⟩
  let r : ChartRoots (atPrime n) (B.map (atLevel n)) :=
    ⟨h.change n,fun b => atLevel n (z b),fun b => image_root (hz b) n,
      fun b => (compatible n (z b)).trans (hm b)⟩
  have hi : Injective (lineCut _ r) := by
    intro a b eq
    cases a <;> cases b
    · rfl
    · exact (separate _ r eq).elim
    · exact (separate _ r eq.symm).elim
    · rfl
  conv =>
    arg 3
    rw [← show Nat.card Bool = 2 from by rw [Nat.card_eq_fintype_card]; decide]
  apply minimal _ hi (fun _ => small_degree _ _ _)
  intro N
  rw [second_test _ N r]
  constructor
  · rintro (ht|ht)
    · exact ⟨false,ht⟩
    · exact ⟨true,ht⟩
  · rintro ⟨(_|_),hh⟩
    · exact Or.inl hh
    · exact Or.inr hh

end Gross.Norm
