import Gross.TripleLaw

/-! Commutation and the iterated commutator in the finite model. -/

noncomputable section
namespace Gross.BCH

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

variable {R A V : Type} [CommRing R] [AddCommGroup A] [AddCommGroup V] [Module R A] [Module R V]


variable (L : Law R A V)

lemma skew (x y : A) : L.β y x = -L.β x y := by
  have h := L.alt (y+x)
  simp only [map_add,LinearMap.add_apply,L.alt,add_zero,zero_add] at h
  exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)

lemma skew_last (u v : E L) : last L v u = -last L u v := by
  have h := L.alt' (v.x+u.x)
  simp only [map_add,LinearMap.add_apply,L.alt',add_zero,zero_add] at h
  unfold last
  linear_combination h

def bracket (u v : E L) : E L :=
  ⟨0,L.β u.x v.x,last L u v + L.c*(L.φ u.x (L.β u.x v.x)+L.φ v.x (L.β u.x v.x))⟩

lemma bracket_mul (u v : E L) : u*v = bracket L u v * (v*u) := by
  change compose L _ _ = compose L _ (compose L _ _)
  have h : L.β u.x v.x = L.c • L.β u.x v.x + L.c • L.β u.x v.x := by
    rw [← add_smul,← two_mul,L.half,one_smul]
  apply E.ext
  · simp [compose,bracket,add_comm]
  · simp only [compose,bracket,skew L u.x v.x,map_zero,LinearMap.zero_apply,smul_zero,
      add_zero,smul_neg]
    calc
      _ = (L.c • L.β u.x v.x + L.c • L.β u.x v.x) +
          (v.b + u.b + -(L.c • L.β u.x v.x)) := by abel
      _ = _ := by rw [← h]
  · have he (a b : E L) : last L ⟨0,a.b,a.z⟩ b = -L.φ b.x a.b := by simp [last]
    have hh : last L (bracket L u v) (compose L v u) =
        -(L.φ v.x (L.β u.x v.x)+L.φ u.x (L.β u.x v.x)) := by
      simpa only [bracket,compose,map_add,LinearMap.add_apply] using he (bracket L u v) (compose L v u)
    simp only [compose] at hh ⊢
    rw [hh]
    simp only [bracket,skew L u.x v.x,map_zero,LinearMap.zero_apply,
      map_add,map_neg,skew_last L u v]
    linear_combination last L u v * L.half

lemma commutes (u v : E L) : u*v = v*u ↔ L.β u.x v.x = 0 ∧ last L u v = 0 := by
  rw [bracket_mul,mul_eq_right]
  constructor
  · intro h
    have e : L.β u.x v.x = 0 := congrArg E.b h
    have k : last L u v + L.c*(L.φ u.x (L.β u.x v.x)+L.φ v.x (L.β u.x v.x)) = 0 := congrArg E.z h
    exact ⟨e,by simpa [e] using k⟩
  · rintro ⟨h,g⟩
    simp only [bracket,h,g,map_zero,mul_zero,add_zero]
    rfl

theorem iterated (t u v : E L) :
    bracket L t (bracket L u v) = ⟨0,0,L.φ t.x (L.β u.x v.x)⟩ := by
  simp [bracket,last]

theorem derived_abelian (x y u v : E L) :
    bracket L x y * bracket L u v = bracket L u v * bracket L x y := by
  rw [commutes]
  simp [last,bracket]

end Gross.BCH
