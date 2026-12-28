import Gross.Families
import Gross.Stair

/-!
Input to the split calculation. The three equations below represent
annihilation of ordinary units and of the products and quotients of two
conjugate prime generators. They are imposed before any rank assumption.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {I J V K : Type*} [Field K] [AddCommGroup V] [Module K V]

abbrev Tuple (I K : Type*) := I × Bool → K × K

def total (c : Tuple I K) (i : I) : K := (c (i,true)).1 + (c (i,false)).1
def diff (c : Tuple I K) (i : I) : K := (c (i,true)).1 - (c (i,false)).1
def vtotal (c : Tuple I K) (i : I) : K := (c (i,true)).2 + (c (i,false)).2
def vdiff (c : Tuple I K) (i : I) : K := (c (i,true)).2 - (c (i,false)).2

/-- U is the plus unit matrix. B and A come from the plus and minus
prime generators. No rank parameter or defect occurs in the inputs. -/
structure Reciprocity (L : I × Bool → V →ₗ[K] K × K)
    (U : (I → K) →ₗ[K] (J → K)) (B A : (I → K) →ₗ[K] (I → K)) : Prop where
  separates : Separates L
  unitNorm : ∀ a : K, U (fun _ => a) = 0
  plusNorm : ∀ a : K, B (fun _ => a) = 0
  image : ∀ c : Tuple I K, (∃ v, ∀ i, L i v = c i) ↔
    U (total c) = 0 ∧ B (total c) = vtotal c ∧ A (diff c) = vdiff c

def PlusRank (U : (I → K) →ₗ[K] (J → K)) : Prop :=
  ∀ s, U s = 0 → ∃ a, ∀ i, s i = a

variable {L : I × Bool → V →ₗ[K] K × K} {U : (I → K) →ₗ[K] (J → K)}
  {B A : (I → K) →ₗ[K] (I → K)}

namespace Reciprocity
variable (D : Reciprocity L U B A)
include D

theorem realize (z : K × (I → K)) : ∃ v, ∀ i, L i v = signed A i z := by
  obtain ⟨a,x⟩ := z
  let c := fun i => signed A i (a,x)
  have ht : total c = fun _ => a+a := by ext i; simp [total,c]
  have hd : diff c = x+x := by ext i; simp [diff,c]
  have hp : vtotal c = 0 := by ext i; simp [vtotal,c]
  have hm : vdiff c = A x + A x := by ext i; simp [vdiff,c,sub_neg_eq_add]
  apply (D.image c).mpr
  rw [ht,hd,hp,hm,map_add]
  exact ⟨D.unitNorm _,D.plusNorm _,rfl⟩

lemma unique {x y : V} (h : ∀ i, L i x = L i y) : x = y :=
  sub_eq_zero.mp (D.separates (x-y) (fun i => by rw [map_sub,h i,sub_self]))

def realizeMap : K × (I → K) →ₗ[K] V where
  toFun z := (D.realize z).choose
  map_add' x y := D.unique fun i => by
    rw [(D.realize _).choose_spec i,map_add,map_add,(D.realize x).choose_spec i,
      (D.realize y).choose_spec i]
  map_smul' a x := D.unique fun i => by
    rw [(D.realize _).choose_spec i,map_smul,map_smul,(D.realize x).choose_spec i]
    rfl

@[simp] lemma realize_eq (z : K × (I → K)) (i : I × Bool) :
    L i (D.realizeMap z) = signed A i z := (D.realize z).choose_spec _

lemma mem_iff (x y : K × (I → K)) :
    D.realizeMap y ∈ fiber L (D.realizeMap x) ↔ y ∈ fiber (signed A) x := by
  simp only [mem_fiber,D.realize_eq]

variable [CharZero K] [Nonempty I]

lemma injective : Function.Injective D.realizeMap := by
  apply LinearMap.ker_eq_bot.mp
  apply eq_bot_iff.mpr
  rintro ⟨a,x⟩ h
  have he := LinearMap.mem_ker.mp h
  have ht (i : I) : a+x i = 0 ∧ a-x i = 0 := by
    have h1 := D.realize_eq (a,x) (i,true)
    have h2 := D.realize_eq (a,x) (i,false)
    rw [he,map_zero,plus_apply] at h1
    rw [he,map_zero,minus_apply] at h2
    exact ⟨congrArg Prod.fst h1.symm,congrArg Prod.fst h2.symm⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  have ha : a = 0 := by
    apply mul_left_cancel₀ (show (2:K) ≠ 0 from two_ne_zero)
    linear_combination (ht i).1 + (ht i).2
  exact Prod.ext ha (funext fun j => (sub_eq_zero.mp (ht j).2).symm.trans ha)

theorem family [Fintype I] [FiniteDimensional K V] (k : ℕ) (hk : 2 ≤ k)
    (hn : (k-1) * 2^k + 1 ≤ Fintype.card I) : Pencil L k :=
  push_pencil D.injective (fun x y => (D.mem_iff x y).mpr) (signed_family A k hk hn)

omit [Nonempty I] in
theorem surjective (hu : PlusRank U) : Function.Surjective D.realizeMap := by
  intro v
  let c := fun i => L i v
  obtain ⟨hu',hplus,hminus⟩ := (D.image c).mp ⟨v,fun _ => rfl⟩
  obtain ⟨b,he⟩ := hu _ hu'
  have hp : vtotal c = 0 := hplus.symm.trans (by rw [funext he,D.plusNorm])
  let a := b/2
  let x := (2:K)⁻¹ • diff c
  have hx : A x = (2:K)⁻¹ • vdiff c := by unfold x; rw [map_smul,hminus]
  refine ⟨(a,x),D.unique ?_⟩
  rintro ⟨i,t⟩
  have hs : (c (i,true)).1 + (c (i,false)).1 = b := he i
  have hv : (c (i,true)).2 + (c (i,false)).2 = 0 := congrFun hp i
  have hm : A x i = (2:K)⁻¹ * ((c (i,true)).2 - (c (i,false)).2) := congrFun hx i
  have hh : x i = (2:K)⁻¹ * ((c (i,true)).1 - (c (i,false)).1) := rfl
  rw [D.realize_eq]
  change signed A (i,t) (a,x) = c (i,t)
  cases t
  · rw [minus_apply,hh,hm]
    apply Prod.ext
    · change b/2 - _ = _
      linear_combination -hs / 2
    · change -(_ * _) = _
      linear_combination -hv / 2
  · rw [plus_apply,hh,hm]
    apply Prod.ext
    · change b/2 + _ = _
      linear_combination -hs / 2
    · change _ * _ = _
      linear_combination -hv / 2

def coordinates (hu : PlusRank U) : (K × (I → K)) ≃ₗ[K] V :=
  LinearEquiv.ofBijective D.realizeMap ⟨D.injective,D.surjective hu⟩

theorem defect_eq [Finite I] [FiniteDimensional K V] (hu : PlusRank U)
    (x : K × (I → K)) : defect L (D.realizeMap x) = defect (signed A) x := by
  let e := D.coordinates hu
  have he : Carries L (signed A) e.symm.toLinearMap := by
    intro y z hy
    change e.symm z ∈ fiber (signed A) (e.symm y)
    rw [← D.mem_iff]
    change e (e.symm z) ∈ fiber L (e (e.symm y))
    simpa using hy
  have hh := transport (f := e.symm.toLinearMap) e.symm.injective he (e x)
  change finrank K (fiber L (e x)) ≤ finrank K (fiber (signed A) (e.symm (e x))) at hh
  rw [e.symm_apply_apply] at hh
  exact congrArg (fun n : ℕ => n-1) (le_antisymm hh
    (transport D.injective (fun u v => (D.mem_iff u v).mpr) x))

end Reciprocity
end Gross
