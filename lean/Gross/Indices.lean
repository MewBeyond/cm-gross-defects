import Gross.JointPrice

/-! An affine chart for two overlapping rank conditions with a marked direction. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Matrix Module Finset
variable {S Z J H K R : Type} [Fintype S] [Fintype Z] [Fintype J] [Fintype H]
  [Field K] [CommRing R]

abbrev Keys (S Z : Type) := ((S ⊕ Z) × S) ⊕ (Z × S)

structure Index (S J H : Type) [Fintype S] [Fintype J] [Fintype H] where
  f : J → S
  g : H → S
  hf : Function.Injective f
  hg : Function.Injective g
  p : S
  hp : p ∈ spare f

lemma not_extra (f : J → S) (j : J) : f j ∉ spare f :=
  fun h => (mem_sdiff.mp h).2 (mem_image_of_mem f (mem_univ _))

lemma is_chosen (f : J → S) {i : S} (hi : i ∉ spare f) : ∃ j, f j = i := by
  have h : i ∈ univ.image f := Classical.byContradiction fun hn =>
    hi (mem_sdiff.mpr ⟨mem_univ _,hn⟩)
  obtain ⟨j,_,hj⟩ := mem_image.mp h
  exact ⟨j,hj⟩

lemma split_sum (f : J → S) (hf : Function.Injective f) (y : S → R) :
    ∑ i, y i = (∑ j, y (f j)) + ∑ i : spare f, y i := by
  have he : (∑ i : spare f, y i) = ∑ i ∈ spare f, y i :=
    Finset.sum_attach (spare f) y
  rw [he,spare,← sum_image (f := y) (g := f) hf.injOn]
  rw [add_comm, sum_sdiff (subset_univ _)]

namespace Index

variable (d : Index S J H)

abbrev Marks := ↥((spare d.f).erase d.p)
abbrev Fix (J H Z : Type) := (J × H) ⊕ (Z × J) ⊕ (Z × H)
abbrev Hidden := (spare d.f × J) ⊕ (spare d.g × H)
abbrev Data (Z : Type) := S ⊕ Fix J H Z ⊕ d.Hidden ⊕ d.Marks

abbrev k := #(spare d.f)
abbrev t := #(spare d.g)

def slope (x : d.Data Z → R) : S → R := fun i => x (.inl i)
def core (x : d.Data Z → R) (j : J) (h : H) : R := x (.inr (.inl (.inl (j,h))))
def bottom (x : d.Data Z → R) (z : Z) (j : J) : R := x (.inr (.inl (.inr (.inl (z,j)))))
def right (x : d.Data Z → R) (z : Z) (h : H) : R := x (.inr (.inl (.inr (.inr (z,h)))))

def coef (x : d.Data Z → R) (s : S) (j : J) : R :=
  if hs : s ∈ spare d.f then x (.inr (.inr (.inl (.inl (⟨s,hs⟩,j)))))
  else if d.f j = s then 1 else 0

def dual (x : d.Data Z → R) (s : S) (h : H) : R :=
  if hs : s ∈ spare d.g then x (.inr (.inr (.inl (.inr (⟨s,hs⟩,h)))))
  else if d.g h = s then 1 else 0

def mark (x : d.Data Z → R) (s : S) : R :=
  if hs : s ∈ (spare d.f).erase d.p then x (.inr (.inr (.inr ⟨s,hs⟩)))
  else if s = d.p then 1 else 0

def vector (x : d.Data Z → R) (s : S) : R :=
  d.mark x s + -∑ j, if d.f j = s then
    (∑ i : spare d.f, d.coef x i j * d.mark x i) else 0

def vert (x : d.Data Z → R) : Matrix (S ⊕ Z) S R := Matrix.of (Sum.elim
  (fun i s => ∑ j, d.coef x s j * (∑ h, d.dual x i h * d.core x j h))
  (fun z s => ∑ j, d.coef x s j * d.bottom x z j))

def horiz (x : d.Data Z → R) : Matrix (S ⊕ Z) S R := Matrix.of (Sum.elim
  (fun i s => d.vert x (.inl s) i)
  (fun z s => ∑ h, d.dual x s h * d.right x z h))

def output (x : d.Data Z → R) : Keys S Z → R :=
  Sum.elim (fun a => d.vert x a.1 a.2 + if a.1 = Sum.inl a.2 then d.slope x a.2 else 0)
    (fun a => d.horiz x (.inr a.1) a.2)

end Index

end Gross.Spectrum
