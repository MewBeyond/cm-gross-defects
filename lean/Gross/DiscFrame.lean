import Gross.DiscBasis

/-! The complementary system is controlled by six alternating forms. -/

noncomputable section
namespace Gross.Disc

open Matrix Function Slice Submodule
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {R : M14 K} {x : D → K}
  {B : Columns K} {f : Fin 5 → D} {t : K} {A : M64 K}

lemma live_action (v : D → K) (he : augment f R x *ᵥ v = fun _ => 1) (s : Fin 8) :
    active R x (live s) ⬝ᵥ v = 1 := by
  fin_cases s
  · exact congrFun he 0
  · exact congrFun he 1
  · exact congrFun he 2
  · exact congrFun he 3
  · exact congrFun he 4
  · exact congrFun he 5
  · exact congrFun he 6
  · exact congrFun he 7

lemma nonzero_active (hw : IsUnit (augment f R x)) (s : Fin 8) :
    localPair R.mulVecLin (live s) x ≠ 0 := by
  obtain ⟨v,he⟩ := (Matrix.mulVec_surjective_iff_isUnit.mpr hw) (fun _ => 1)
  have ha := live_action (f := f) (R := R) (x := x) v he s
  intro h
  have h₁ : x (live s) = 0 := congrArg Prod.fst h
  have h₂ : (R *ᵥ x) (live s) = 0 := congrArg Prod.snd h
  rw [active_dot,h₁,h₂,zero_mul,zero_mul,sub_zero] at ha
  exact zero_ne_one ha

lemma on_active (h : pencil R *ᵥ x = rhs t)
    (hw : IsUnit (augment f R x)) (hb : augment f R x * B = lower K)
    (u v : Five K) (s : Fin 8) :
    (B *ᵥ u) (live s) * (R *ᵥ (B *ᵥ v)) (live s) =
    (R *ᵥ (B *ᵥ u)) (live s) * (B *ᵥ v) (live s) := by
  have e (w : Five K) := of_cross (nonzero_active hw s)
    (mem_relaxed.mp (kernel_columns h hb w).1 (live s))
  by_cases hn : localPair R.mulVecLin (live s) (B *ᵥ u) = 0
  · exact (show (localPair R.mulVecLin (live s) (B *ᵥ u)).1 * _ =
        (localPair R.mulVecLin (live s) (B *ᵥ u)).2 * _ from by rw [hn]; simp)
  exact cross (((e u).swap hn).trans (e v))

lemma signed_equations (h : pencil R *ᵥ x = rhs t)
    (hw : IsUnit (augment f R x)) (hb : augment f R x * B = lower K)
    (ha : front R B * A = -back R B) (hp : IsUnit (front R B)) (u v : Five K) :
    embed B v ∈ relaxed (signed R.mulVecLin) (embed B u) ↔ graph A u v := by
  rw [← solve_graph _ _ _ hp ha,← linear_rows,mem_relaxed,embed_apply,embed_apply]
  constructor
  · intro hs z
    simpa using hs (silent z,true)
  intro hs
  rintro ⟨i,b⟩
  have he : (B *ᵥ u) i * (R *ᵥ (B *ᵥ v)) i =
      (R *ᵥ (B *ᵥ u)) i * (B *ᵥ v) i := by
    rcases partition i with ⟨z,rfl⟩|⟨s,rfl⟩
    · exact hs z
    exact on_active h hw hb u v s
  cases b <;> simpa using he

def frame_of (h : pencil R *ᵥ x = rhs t)
    (hw : IsUnit (augment f R x)) (hb : augment f R x * B = lower K)
    (ha : front R B * A = -back R B) (hp : IsUnit (front R B)) :
    Frame (signed R.mulVecLin) (LinearMap.range (embed B)) A where
  e := embed B
  inj := embed_injective h hb
  span := rfl
  eqs u v := mem_relaxed.symm.trans (signed_equations h hw hb ha hp u v)

theorem separates_signed [CharZero K] (R : M14 K) : Separates (signed R.mulVecLin) := by
  rintro ⟨a,y⟩ hy
  have f (i) : a + y i = 0 := by simpa using congrArg Prod.fst (hy (i,true))
  have g (i) : a - y i = 0 := by simpa using congrArg Prod.fst (hy (i,false))
  have h : a = 0 := by
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    linear_combination f 0 + g 0
  subst a
  exact Prod.ext rfl (funext fun i => (zero_add _).symm.trans (f i))

end Gross.Disc
