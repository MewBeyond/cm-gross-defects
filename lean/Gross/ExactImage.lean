import Gross.Characters
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! An alternative to assuming sufficiency in the character sequence.
Only the lower dimension bound, separation, the cyclotomic character
and necessary local equations are needed when the plus rank is full. -/

noncomputable section
namespace Gross.ImageTest

open Module Function
set_option autoImplicit false

variable {K W I J : Type*} [Field K] [CharZero K] [AddCommGroup W] [Module K W]
  {U : (I → K) →ₗ[K] (J → K)} {B A : (I → K) →ₗ[K] (I → K)}

def Solution (U : (I → K) →ₗ[K] (J → K)) (B A : (I → K) →ₗ[K] (I → K))
    (c : Tuple I K) : Prop :=
  U (total c) = 0 ∧ B (total c) = vtotal c ∧ A (diff c) = vdiff c

def project (K : Type*) [Field K] (j : I) : Tuple I K →ₗ[K] K × (I → K) where
  toFun c := (total c j,diff c)
  map_add' x y := by
    apply Prod.ext
    · change total (x+y) j = total x j + total y j
      simp [total]
      ring
    · funext i
      change diff (x+y) i = diff x i + diff y i
      simp [diff]
      ring
  map_smul' a x := by
    apply Prod.ext
    · change total (a • x) j = a * total x j
      simp [total,mul_add]
    · funext i
      change diff (a • x) i = a * diff x i
      simp [diff,mul_sub]

lemma determine (hu : PlusRank U) (j : I) {x y : Tuple I K}
    (hx : Solution U B A x) (hy : Solution U B A y)
    (he : project K j x = project K j y) : x = y := by
  have ht : total x = total y := by
    obtain ⟨_,ha⟩ := hu _ hx.1
    obtain ⟨_,hb⟩ := hu _ hy.1
    have hj : total x j = total y j := congrArg Prod.fst he
    exact funext fun i =>
      ((ha i).trans (ha j).symm).trans (hj.trans ((hb j).trans (hb i).symm))
  have hd : diff x = diff y := congrArg Prod.snd he
  have hv : vtotal x = vtotal y := by rw [← hx.2.1,← hy.2.1,ht]
  have hw : vdiff x = vdiff y := by rw [← hx.2.2,← hy.2.2,hd]
  funext z
  obtain ⟨i,t⟩ := z
  have e := congrFun ht i
  have f := congrFun hd i
  have g := congrFun hv i
  have h := congrFun hw i
  unfold total at e
  unfold diff at f
  unfold vtotal at g
  unfold vdiff at h
  cases t <;> apply Prod.ext
  · linear_combination (e-f)/2
  · linear_combination (g-h)/2
  · linear_combination (e+f)/2
  · linear_combination (g+h)/2

variable [Fintype I] [FiniteDimensional K W] {L : I × Bool → W →ₗ[K] K × K}

def Necessary (L : I × Bool → W →ₗ[K] K × K)
    (U : (I → K) →ₗ[K] (J → K)) (B A : (I → K) →ₗ[K] (I → K)) : Prop :=
  ∀ w, Solution U B A (fun i => L i w)

def Cyclo (L : I × Bool → W →ₗ[K] K × K) : Prop :=
  ∀ a : K, ∃ w, ∀ i, L i w = (a,0)

omit [Fintype I] [FiniteDimensional K W] in
lemma norms (hc : Cyclo L) (hn : Necessary L U B A) (a : K) :
    U (fun _ => a) = 0 ∧ B (fun _ => a) = 0 := by
  obtain ⟨w,hw⟩ := hc (a/2)
  have ht : total (fun i => L i w) = fun _ => a := by
    funext i
    simp [total,hw]
  have hv : vtotal (fun i => L i w) = 0 := by funext i; simp [vtotal,hw]
  rw [← ht,(hn w).1,(hn w).2.1,hv]
  exact ⟨rfl,rfl⟩

theorem sufficient (j : I) (hs : Separates L) (hc : Cyclo L)
    (hl : 1 + Fintype.card I ≤ finrank K W) (hn : Necessary L U B A)
    (hu : PlusRank U) : Reciprocity L U B A := by
  let f := LinearMap.pi L
  let P := (project K j).comp f
  have hi : Injective P := by
    intro x y he
    have e := determine hu j (hn x) (hn y) he
    exact sub_eq_zero.mp (hs (x-y) fun i => by rw [map_sub,congrFun e i,sub_self])
  have he : finrank K W = finrank K (K × (I → K)) := by
    apply le_antisymm
    · rw [← LinearMap.finrank_range_of_inj hi]
      exact (LinearMap.range P).finrank_le
    · rwa [Module.finrank_prod,Module.finrank_self,finrank_pi]
  have hp := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi
  refine ⟨hs,fun a => (norms hc hn a).1,fun a => (norms hc hn a).2,fun c => ⟨?_,?_⟩⟩
  · rintro ⟨w,hw⟩
    rw [← funext hw]
    exact hn w
  · intro h
    obtain ⟨w,hw⟩ := hp (project K j c)
    exact ⟨w,fun i => congrFun (determine hu j (hn w) h hw) i⟩

end Gross.ImageTest
