import Gross.Prescription

/-! From first-order solutions for individual matrix units over F
to a single solution over the polynomial ring. -/

noncomputable section
namespace Gross.Bilateral

open Matrix MvPolynomial
open scoped Classical
set_option autoImplicit false

variable {S Z F A B I T R : Type} [Field F] [CommRing R]

theorem one_map {I : Type} [DecidableEq I] (f : F →+* R) :
    (1 : Matrix I I F).map f = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply,h]

theorem zero_map {I T : Type} (f : F →+* R) :
    (0 : Matrix I T F).map f = 0 := by ext; simp

variable [Fintype S] [Fintype Z] [Fintype I] [Fintype T]

def Base.map {P : Type} [Fintype P] (b : Base P I T F) (f : F →+* R) : Base P I T R where
  N := b.N.map f
  U := b.U.map f
  V := b.V.map f
  L := b.L.map f
  G := b.G.map f
  nu := by rw [← Matrix.map_mul,b.nu,zero_map]
  vn := by rw [← Matrix.map_mul,b.vn,zero_map]
  lu := by rw [← Matrix.map_mul,b.lu,one_map]
  vg := by rw [← Matrix.map_mul,b.vg,one_map]

structure Layout (S Z I T A B F : Type) [Fintype S] [Fintype Z] [Fintype I] [Fintype T]
    [Field F] where
  b : Base (S ⊕ Z) I T F
  dpos : A ↪ S
  vpos : (I ⊕ B) ↪ S
  hr : ∀ z i, b.U (.inr z) i = 0
  hl : ∀ z i, b.V i (.inr z) = 0
  initial : ∀ s, mark b.U s = 1

structure Tangent (l : Layout S Z I T A B F) (D : Square S Z F) where
  d : S → F
  w : Step l.b (D - diagonal Z d)
  hr : ∀ z i, w.H (.inr z) i = 0
  hl : ∀ z i, w.J i (.inr z) = 0
  sd : ∀ i, d (l.dpos i) = 0
  sv : ∀ i, mark w.H (l.vpos i) = 0

namespace Blend

abbrev Marker (S Z : Type) := (S ⊕ Z) × (S ⊕ Z)

def single (i : Marker S Z) : Square S Z F :=
  Matrix.of fun a b => if i = (a,b) then 1 else 0

variable (O : Type)

def combine (x : Marker S Z → F) : Pol S Z O F :=
  ∑ i : Marker S Z, X (.inl i.1,i.2) * C (x i)

variable {V W P : Type}

def mix (M : Marker S Z → Matrix V W F) : Matrix V W (Pol S Z O F) :=
  Matrix.of fun i j => combine O (fun a => M a i j)

lemma vanishes {x : Marker S Z → F} (h : ∀ i, x i = 0) :
    combine O x = 0 := by simp [combine,h]

lemma in_origin (x : Marker S Z → F) : combine O x ∈ Change.origin _ F :=
  (Change.origin _ F).sum_mem fun _ _ => (Change.origin _ F).mul_mem_right _ (Change.var _)

lemma sum [Fintype W] (x : Marker S Z → W → F) :
    combine O (fun a => ∑ i, x a i) = ∑ i, combine O (fun a => x a i) := by
  simp only [combine,map_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma mul_right [Fintype W] (D : Marker S Z → Matrix V W F) (M : Matrix W P F) :
    mix O (fun a => D a * M) = mix O D * M.map C := by
  ext i j
  simp only [mix,of_apply,Matrix.mul_apply,Matrix.map_apply]
  rw [sum O (fun a k => D a i k * M k j)]
  simp [combine,Finset.sum_mul,mul_assoc]

lemma mul_left [Fintype W] (M : Matrix V W F) (D : Marker S Z → Matrix W P F) :
    mix O (fun a => M * D a) = M.map C * mix O D := by
  ext i j
  simp only [mix,of_apply,Matrix.mul_apply,Matrix.map_apply]
  rw [sum O (fun a k => M i k * D a k j)]
  simp [combine,Finset.mul_sum,mul_left_comm]

lemma neg (D : Marker S Z → Matrix V W F) :
    mix O (fun a => -D a) = -mix O D := by
  ext
  simp [mix,combine]

lemma zero : mix O (fun _ : Marker S Z => (0 : Matrix V W F)) = 0 := by
  ext
  simp [mix,combine]

lemma matrix_units (x : Marker S Z → S → F) :
    mix O (fun a => single a - diagonal Z (x a)) =
      indeterminates S Z O F - diagonal Z (fun j => combine O (fun a => x a j)) := by
  have h (i j : S ⊕ Z) : combine O (fun a => single a i j : Marker S Z → F) =
      X (.inl i,j) := by
    simp [combine,single,apply_ite C,mul_ite]
  ext i j
  simp only [mix,of_apply,Matrix.sub_apply,indeterminates]
  have sub (x y : Marker S Z → F) :
      combine O (fun a => x a - y a) = combine O x - combine O y := by
    simp [combine,mul_sub,Finset.sum_sub_distrib]
  rw [sub (fun a => single a i j) (fun a => diagonal Z (x a) i j),h]
  by_cases he : i = j
  · subst i
    cases j <;> simp [diagonal,combine]
  · simp [diagonal,he,combine]

end Blend
end Gross.Bilateral
