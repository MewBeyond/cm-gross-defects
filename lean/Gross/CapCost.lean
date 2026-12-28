import Gross.CapEnvelope
import Mathlib.Data.Finset.Lattice.Fold

/-! Optimization of the degree and exponent criteria over a finite list of diagonal lattices. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000




structure Shape where
  lo : ℕ
  mid : ℕ
  hi : ℕ
  fst : lo ≤ mid
  snd : mid ≤ hi

namespace Shape

def fits (a n : Shape) (w : ℕ) : Prop :=
  n.hi + a.lo ≤ w ∧ n.mid + a.mid ≤ w ∧ n.lo + a.hi ≤ w

def size (n : Shape) := n.lo+n.mid+n.hi

def cost (a : Shape) : ℕ := max a.hi ((a.size+1)/2)

def remaining (a n : Shape) : ℕ :=
  max (max (n.hi+a.lo) (n.mid+a.mid)) (n.lo+a.hi) - n.size

theorem prescribed (a n : Shape) (j : ℕ) :
    a.fits n (n.size+j) ↔ a.remaining n ≤ j := by
  unfold remaining fits
  omega

theorem arbitrary (a : Shape) (m : ℕ) :
    (∃ n, size n = m ∧ a.fits n m) ↔ a.cost ≤ m := by
  have ha := a.fst
  have hb := a.snd
  unfold cost size fits
  constructor
  · rintro ⟨n,hn,he⟩
    omega
  intro h
  let x := min m (m-a.lo)
  let y := min (m-x) (m-a.mid)
  let z := m-x-y
  have hx : y ≤ x := by unfold y x;omega
  have hy : z ≤ y := by unfold z y x;omega
  refine ⟨⟨z,y,x,hy,hx⟩,?_⟩
  dsimp only [z,y,x]
  omega

def level (r s t : ℕ) (h : t ≤ s) : Shape :=
  ⟨r-s,r-t,r,by omega,by omega⟩

def cyclic (m : ℕ) : Shape := ⟨0,0,m,le_rfl,Nat.zero_le _⟩

theorem level_minimum (r s t : ℕ) (h : t ≤ s) :
    (level r s t h).cost = r + ((r-(s+t)+1)/2) := by
  unfold cost size level
  dsimp
  omega

theorem cyclic_minimum (r s t : ℕ) (h : t ≤ s) (m : ℕ) :
    (level r s t h).remaining (cyclic m) = r - min m s := by
  unfold remaining size level cyclic
  dsimp
  omega

end Shape

variable {J : Type} [Fintype J] [Nonempty J]

theorem over_bases (A : J → Shape) (m : ℕ) :
    (∃ u n, Shape.size n = m ∧ (A u).fits n m) ↔
      univ.inf' univ_nonempty (fun u => (A u).cost) ≤ m := by
  simp only [Shape.arbitrary,Finset.inf'_le_iff,mem_univ,true_and]

theorem over_bases_prescribed (A : J → Shape) (n : Shape) (j : ℕ) :
    (∃ u, (A u).fits n (n.size+j)) ↔
      univ.inf' univ_nonempty (fun u => (A u).remaining n) ≤ j := by
  simp only [Shape.prescribed,Finset.inf'_le_iff,mem_univ,true_and]

end Gross.Capitulation
