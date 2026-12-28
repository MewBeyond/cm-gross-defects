import Gross.MinJacobi
import Gross.LayerBaer

/-! Eliminate all third-weight characters over the full level ring when the Pfaffian is a unit. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

lemma pure_eval (f : Dual R (Double R)) (t : R × R) (u : Vec R) :
    f (purePair t u) = t.1*f (u,0) + t.2*f (0,u) := by
  have h : purePair t u = t.1 • (u,0) + t.2 • (0,u) := by
    simp [purePair,Prod.smul_mk]
  rw [h,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]

lemma factor {a b c d : R} (f : Dual R (Double R)) (h : c*a+d*b = 1)
    (hz : ∀ u, f (purePair (a,b) u) = 0) (t : R × R) (u : Vec R) :
    f (purePair t u) = f (purePair (-d,c) u) * row (-b) a t := by
  have he := hz u
  rw [pure_eval] at he
  rw [pure_eval,pure_eval]
  change a*f (u,0) + b*f (0,u) = 0 at he
  change t.1*f (u,0) + t.2*f (0,u) =
    (-d*f (u,0) + c*f (0,u)) * ((-b)*t.1 + a*t.2)
  linear_combination (c*t.1+d*t.2)*he - (t.1*f (u,0)+t.2*f (0,u))*h

variable (B : Data M) (x y : Vec R)

lemma perfect_zero (h : test B x y) (f : Dual R (Double R))
    (hf : relations3 B x y ≤ LinearMap.ker f) : f = 0 := by
  let a := pair B 1 0 x y
  let b := pair B 0 1 x y
  have hu : IsUnit (pf (-b) a (B.tail (-b) a)) := h
  obtain ⟨c,d,he⟩ := pf_bezout B a b hu
  let η := f.comp (purePair (-d,c))
  have hz (u : Vec R) : f (purePair (a,b) u) = 0 := by
    apply LinearMap.mem_ker.mp
    exact hf (Submodule.subset_span (Or.inr (Or.inl ⟨u,rfl⟩)))
  have heq : Equation B (-b) a η := by
    intro u v w
    have hh : f (cyclic B u v w) = 0 := by
      apply LinearMap.mem_ker.mp
      exact hf (Submodule.subset_span (Or.inr (Or.inr ⟨u,v,w,rfl⟩)))
    rw [cyclic,map_add,map_sub,factor f he hz (value B v w),
      factor f he hz (value B u w),factor f he hz (value B u v),
      pair_rows,pair_rows,pair_rows] at hh
    exact hh
  have hη := equation_zero B η heq hu
  have kill (t : R × R) (u : Vec R) : f (purePair t u) = 0 := by
    rw [factor f he hz]
    change η u * _ = 0
    rw [hη,LinearMap.zero_apply,zero_mul]
  apply LinearMap.ext
  rintro ⟨u,v⟩
  have e : purePair (1,0) u + purePair (0,1) v = (u,v) := by simp [purePair]
  change f (u,v) = 0
  rw [← e,map_add,kill,kill,zero_add]

theorem third_zero {n : ℕ} {D : M4 (Coeff n)} (U : Data D)
    (a b : Vec (Coeff n)) (h : test U a b) :
    Subsingleton (Third U a b) := by
  let L := relations3 U a b
  have all (z : Third U a b) : z = 0 := by
    obtain ⟨w,rfl⟩ := L.mkQ_surjective z
    apply Layer.separates (N := 101^(n+1))
    intro f
    have hf : L ≤ LinearMap.ker (f.comp L.mkQ) := by
      intro x hx
      have he : L.mkQ x = 0 := by rwa [← LinearMap.mem_ker,ker_mkQ]
      rw [LinearMap.mem_ker,LinearMap.comp_apply,he,map_zero]
    exact LinearMap.congr_fun (perfect_zero U a b h _ hf) w
  exact ⟨fun v w => (all v).trans (all w).symm⟩

end Gross.Minimum
