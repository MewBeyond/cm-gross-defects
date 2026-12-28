import Gross.NormSmall
import Gross.NormDescent

/-! Failure is equivalent to the containment of one of the first layers. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

variable {n : ℕ} {D : M4 (Coeff n)} (B : Data D) (N : Submodule (Coeff n) (Point (Coeff n)))

def fails (M : M4 R) (L : Submodule R (Point R)) :=
  1 < Nat.card (onGroup M L)

lemma nonzero (I : Submodule (Coeff n) (Coeff n)) :
    1 < Nat.card I ↔ 101^1 ≤ Nat.card I := by
  have h : Nat.card I ∣ 101^(n+1) :=
    ⟨I.toAddSubgroup.index,(card_coeff n).symm.trans I.toAddSubgroup.card_mul_index.symm⟩
  obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow (by decide +kernel : Nat.Prime 101)).mp h
  rw [hk,pow_one]
  cases k with
  | zero => decide
  | succ k =>
    rw [pow_succ]
    have ht : 0 < 101^k := by positivity
    omega

lemma nonzero_pair (I J : Submodule (Coeff n) (Coeff n))
    (h : Nonempty ((↥I × ↥J) ≃ₗ[Coeff n] ↥(obstruction D N))) :
    fails D N ↔ 101^1 ≤ Nat.card I ∨ 101^1 ≤ Nat.card J := by
  obtain ⟨f⟩ := h
  obtain ⟨e⟩ := descent D N
  rw [fails,← Nat.card_congr (f.trans e).toEquiv,Nat.card_prod,← nonzero,← nonzero]
  have hi : 0 < Nat.card I := Nat.card_pos
  have hj : 0 < Nat.card J := Nat.card_pos
  constructor
  · contrapose!
    rintro ⟨a,b⟩
    simpa using (Nat.mul_le_mul a b)
  · rintro (a|b)
    · exact lt_of_lt_of_le a (Nat.le_mul_of_pos_right _ hj)
    exact lt_of_lt_of_le b (Nat.le_mul_of_pos_left _ hi)

lemma first_test (h : Fits (atPrime n) false B) :
    fails D N ↔ N ≤ largeCut (n := n) (k := 1) (by omega) := by
  rw [nonzero_pair N _ _ (first_structure B h N),or_self,large_iff (by omega)]

def lineCut (r : ChartRoots (atPrime n) B) (b : Bool) :=
  smallCut (n := n) (k := 1) (by omega) B (r.z b)

theorem second_test (r : ChartRoots (atPrime n) B) :
    fails D N ↔ N ≤ lineCut B r false ∨ N ≤ lineCut B r true := by
  rw [nonzero_pair N _ _ (second_structure B N r)]
  exact or_congr (small_iff _ _ _ _) (small_iff _ _ _ _)

lemma separate (r : ChartRoots (atPrime n) B) :
    lineCut B r false ≠ lineCut B r true := by
  let z := r.z false
  let t := r.z true
  let v := quad (B.tail 1 z i₁) (-z) 1 0
  let h : 1 ≤ n+1 := by omega
  have he : project B z v = (0,0) := by
    simp [project,col,Data.graph,Data.second,dot,v,quad,i₀,i₁,i₂,i₃]
  have hg : dot (B.second t) v = t-z := by
    simp [Data.second,dot,v,quad,i₀,i₁,i₂,i₃]
    ring
  have hx : ((0,v) : Point (Coeff n)) ∈ lineCut B r false := by
    change pairMap h B z (0,v) = 0
    exact (congrArg (Prod.map (digit h) (digit h)) he).trans (Prod.ext (map_zero _) (map_zero _))
  intro e
  rw [e] at hx
  have h' : digit h (dot (B.second t) v) = 0 := congrArg Prod.snd
    (show pairMap h B t (0,v) = 0 from hx)
  rw [hg,← neg_sub,map_neg,neg_eq_zero] at h'
  letI : Nontrivial (ZMod (101^1)) := by rw [pow_one]; infer_instance
  exact ((distinct B r).map (digit h)).ne_zero h'

end Gross.Norm
