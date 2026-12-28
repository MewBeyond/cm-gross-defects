import Gross.NormCuts

/-! Fixed quotient of rank two at each split root. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

variable {n k : ℕ} {D : M4 (Coeff n)} (h : k ≤ n+1) (B : Data D) (z : Coeff n)

def pairMap (h : k ≤ n+1) (B : Data D) (z : Coeff n) :
    Point (Coeff n) →+ ZMod (101^k) × ZMod (101^k) where
  toFun w := (digit h (dot (col B z) w.2),digit h (dot (B.second z) w.2))
  map_zero' := by simp [dot]
  map_add' w v := by
    simp only [Prod.snd_add,Prod.mk_add_mk,dot,Pi.add_apply,map_add,map_mul,Prod.mk.injEq]
    constructor <;> ring

lemma pair_mul (c : Coeff n) (w : Point (Coeff n)) (hw : pairMap h B z w = 0) :
    pairMap h B z (c • w) = 0 := by
  have e (x : Vec (Coeff n)) : dot x (c • w.2) = c * dot x w.2 := by
    simp only [dot,Pi.smul_apply,smul_eq_mul]
    ring
  simp only [pairMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.mk_eq_zero,Prod.smul_snd,e,
    map_mul] at hw ⊢
  rw [hw.1,hw.2,mul_zero]
  exact ⟨rfl,rfl⟩

def smallCut (h : k ≤ n+1) (B : Data D) (z : Coeff n) :=
  cut (pairMap h B z) (pair_mul h B z)

lemma first_pair (x y : Coeff n) : project B z (quad x y 0 0) = (x,y) := by
  simp [project,col,Data.graph,Data.second,dot,quad,i₀,i₁,i₂,i₃]

lemma small_degree : fieldDegree (smallCut h B z) = 101^(k*2) := by
  have hs : Surjective (pairMap h B z) := by
    rintro ⟨x,y⟩
    obtain ⟨a,rfl⟩ := ZMod.ringHom_surjective (digit h) x
    obtain ⟨b,rfl⟩ := ZMod.ringHom_surjective (digit h) y
    refine ⟨(0,quad a b 0 0),?_⟩
    exact congrArg (Prod.map (digit h) (digit h)) (first_pair B z a b)
  rw [smallCut,degree_cut _ _ hs,Nat.card_prod,Nat.card_zmod,pow_mul,pow_two]

lemma small_iff (N : Submodule (Coeff n) (Point (Coeff n))) :
    101^k ≤ Nat.card (kill N (project B z)) ↔ N ≤ smallCut h B z := by
  have e : n+1-k+k = n+1 := by omega
  rw [depth e]
  change (∀ w ∈ N, (101^(n+1-k) : Coeff n) • project B z w.2 = 0) ↔
    ∀ ⦃w⦄, w ∈ N → pairMap h B z w = 0
  refine forall_congr' fun w => forall_congr' fun _ => ?_
  simp only [project,pairMap,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Prod.smul_mk,
    Prod.mk_eq_zero,smul_eq_mul]
  exact and_congr (digit_kill e _) (digit_kill e _)

end Gross.Norm
