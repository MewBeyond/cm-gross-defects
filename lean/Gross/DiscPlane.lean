import Gross.DiscPadic
import Gross.ZarSlice

/-! Passing between a complementary five-space and its ten minor coordinates. -/

noncomputable section
namespace Gross.Disc

open Slice Function
set_option autoImplicit false
set_option maxHeartbeats 1250000

variable {K : Type} [Field K]

abbrev Five (K : Type) := Fin 5 → K

def minor (u v : Five K) (i j : Fin 5) := u i * v j - u j * v i

def head6 (u v : Five K) : Fin 6 → K :=
  ![minor u v 0 1,minor u v 0 2,minor u v 0 3,minor u v 0 4,minor u v 1 2,minor u v 1 3]

def graph (A : Coeff K) (u v : Five K) : Prop :=
  ∀ s, head6 u v s = entry A s (minor u v 1 4) (minor u v 2 3)
    (minor u v 2 4) (minor u v 3 4)

variable {u v : Five K} {A : Coeff K}

lemma dependent (hu : u ≠ 0) (hz : ∀ i j, minor u v i j = 0) : Along K u v := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hu
  change u i ≠ 0 at hi
  refine ⟨v i/u i,funext fun j => ?_⟩
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hi,mul_comm,mul_comm (v i)]
  exact sub_eq_zero.mp (hz i j)

lemma graph_point (h : graph A u v) (hu : u ≠ 0) (hv : ¬ Along K u v) : point A := by
  refine ⟨minor u v 1 4,minor u v 2 3,minor u v 2 4,minor u v 3 4,?_,?_⟩
  · unfold meets
    rw [← h,← h,← h,← h,← h,← h]
    exact minors u v
  rintro ⟨h6,h7,h8,h9⟩
  have hz (s) : head6 u v s = 0 := by simp [h s,h6,h7,h8,h9,entry]
  have h0 : minor u v 0 1 = 0 := hz 0
  have h1 : minor u v 0 2 = 0 := hz 1
  have h2 : minor u v 0 3 = 0 := hz 2
  have h3 : minor u v 0 4 = 0 := hz 3
  have h4 : minor u v 1 2 = 0 := hz 4
  have h5 : minor u v 1 3 = 0 := hz 5
  apply hv
  apply dependent hu
  have inv {i j : Fin 5} (e : minor u v i j = 0) : minor u v j i = 0 :=
    sub_eq_zero.mpr (sub_eq_zero.mp e).symm
  have diag (i : Fin 5) : minor u v i i = 0 := sub_self _
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [diag,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,inv h0,inv h1,inv h2,inv h3,
      inv h4,inv h5,inv h6,inv h7,inv h8,inv h9]

theorem graph_solution {w : Three K} (hw : system A w = 0) :
    ∃ u v, graph A u v ∧ u ≠ 0 ∧ ¬ Along K u v := by
  let u : Five K := ![affine A w 3,1,w 1,w 2,0]
  let v : Five K := ![-affine A w 0,0,affine A w 4,affine A w 5,1]
  have hb : affine A w 0*w 1-affine A w 1+affine A w 3*affine A w 4 = 0 := congrFun hw 0
  have hc : affine A w 0*w 2-affine A w 2+affine A w 3*affine A w 5 = 0 := congrFun hw 1
  have hh : affine A w 4*w 2-affine A w 5*w 1+w 0 = 0 := congrFun hw 2
  have h7 : minor u v 2 3 = w 0 := by
    simp [minor,u,v]
    linear_combination -hh
  have h6 : minor u v 1 4 = 1 := by simp [minor,u,v]
  have h8 : minor u v 2 4 = w 1 := by simp [minor,u,v]
  have h9 : minor u v 3 4 = w 2 := by simp [minor,u,v]
  refine ⟨u,v,?_,?_,?_⟩
  · intro s
    rw [h6,h7,h8,h9]
    change head6 u v s = affine A w s
    fin_cases s <;> simp [head6,minor,u,v]
    · linear_combination hb
    · linear_combination hc
  · intro h
    exact one_ne_zero (congrFun h 1 : (1:K) = 0)
  rintro ⟨t,h⟩
  have he := congrFun h 4
  simp [u,v] at he

variable {V I : Type} [AddCommGroup V] [Module K V]
    {L : I → V →ₗ[K] K × K} {C : Submodule K V}

structure Frame (L : I → V →ₗ[K] K × K) (C : Submodule K V) (A : Coeff K) where
  e : Five K →ₗ[K] V
  inj : Injective e
  span : LinearMap.range e = C
  eqs : ∀ u v, (∀ i, (L i (e u)).1 * (L i (e v)).2 =
    (L i (e u)).2 * (L i (e v)).1) ↔ graph A u v

theorem from_plane (b : Frame L C A) (h : Plane L C) : point A := by
  rw [← b.span] at h
  obtain ⟨_,⟨u,rfl⟩,_,⟨v,rfl⟩,hu,hv,h⟩ := h
  apply graph_point ((b.eqs u v).mp h)
  · rintro rfl
    exact hu (map_zero _)
  rintro ⟨t,rfl⟩
  exact hv ⟨t,map_smul _ _ _⟩

theorem to_plane (b : Frame L C A) {w : Three K} (hw : system A w = 0) : Plane L C := by
  obtain ⟨u,v,h,hu,hv⟩ := graph_solution hw
  have hm (x) : b.e x ∈ C := b.span.le (show b.e x ∈ LinearMap.range b.e from ⟨x,rfl⟩)
  refine ⟨b.e u,hm u,b.e v,hm v,?_,?_,(b.eqs u v).mpr h⟩
  · exact fun he => hu (b.inj (he.trans (map_zero _).symm))
  rintro ⟨t,ht⟩
  exact hv ⟨t,b.inj (ht.trans (map_smul _ _ _).symm)⟩

end Gross.Disc
