import Gross.Profile
import Gross.Simultaneous
import Gross.Grow

/-! Independent rectangles, supported vectors and diagonal changes. -/

noncomputable section
namespace Gross.Sweep

open Matrix Module Submodule Finset
open scoped Classical
set_option autoImplicit false

variable {K F I : Type} [Field K] [Field F] [Algebra F K] [Fintype I]
  {M N L : Matrix I I K} {A C T V U B D P Q W : Finset I} {p : I} {v y : I → K}

def rect (M : Matrix I I K) (A C : Finset I) : Matrix A C K :=
  M.submatrix Subtype.val Subtype.val

def Free (F : Type) [Field F] [Algebra F K] (M : Matrix I I K) (A C : Finset I) :=
  Generic F (rect M A C)

def OnSet (C : Finset I) (v : I → K) : Prop := ∀ i, i ∉ C → v i = 0

def Zeros (M : Matrix I I K) (A : Finset I) (v : I → K) : Prop :=
  ∀ i ∈ A, (M *ᵥ v) i = 0

def Delta (D : Finset I) (M N : Matrix I I K) : Prop :=
  ∀ i j, i ≠ j ∨ i ∉ D → N i j = M i j

omit [Fintype I] [Field K] in
lemma Delta.trans (e : Delta B M N) (f : Delta Q N L)
    (hb : B ⊆ D) (hq : Q ⊆ D) : Delta D M L := by
  intro i j h
  exact (f i j (h.imp_right (fun g t => g (hq t)))).trans
    (e i j (h.imp_right (fun g t => g (hb t))))

omit [Fintype I] [Field K] in
lemma Delta.transpose (e : Delta B M N) : Delta B Mᵀ Nᵀ := by
  intro i j h
  by_cases hi : j = i
  · subst j
    exact e _ _ h
  exact e _ _ (.inl hi)

lemma Delta.mul (e : Delta D M N) (h : ∀ i ∈ D, v i = 0) : N *ᵥ v = M *ᵥ v := by
  ext i
  change (∑ j, N i j * v j) = ∑ j, M i j * v j
  apply sum_congr rfl
  intro j _
  by_cases hi : i = j ∧ i ∈ D
  · rw [← hi.1,h i hi.2,mul_zero,mul_zero]
  rw [e i j (not_and_or.mp hi)]

omit [Fintype I] in
lemma OnSet.mono (e : OnSet U v) (hu : U ⊆ C) : OnSet C v :=
  fun i h => e i fun a => h (hu a)

omit [Fintype I] in
lemma Free.mono (h : Free F M A C) (ha : V ⊆ A) (hc : U ⊆ C) : Free F M V U :=
  AlgebraicIndependent.comp h
    (fun ij : ↥V × ↥U => (⟨ij.1.val,ha ij.1.2⟩,⟨ij.2.val,hc ij.2.2⟩))
    (fun _ _ e => Prod.ext (Subtype.ext (congrArg (fun x => x.1.val) e))
      (Subtype.ext (congrArg (fun x => x.2.val) e)))

omit [Fintype I] in
lemma Free.transpose (h : Free F M A C) : Free F Mᵀ C A :=
  AlgebraicIndependent.comp h Prod.swap Prod.swap_injective

lemma generic_all (h : Generic F M) : Free F M univ univ :=
  AlgebraicIndependent.comp h (fun ij : ↥(univ : Finset I) × ↥(univ : Finset I) => (ij.1.val,ij.2.val))
    (fun _ _ e => Prod.ext (Subtype.ext (congrArg (@Prod.fst I I) e)) (Subtype.ext (congrArg (@Prod.snd I I) e)))

def extend (C : Finset I) (u : C → K) (i : I) := if hi : i ∈ C then u ⟨i,hi⟩ else 0

omit [Fintype I] in
lemma extend_on (C : Finset I) (u : C → K) : OnSet C (extend C u) :=
  fun _ hi => dif_neg hi

omit [Fintype I] in
lemma extend_sub (u : C → K) (i : C) : extend C u i = u i := dif_pos i.2

lemma row (M : Matrix I I K) (h : OnSet C v) (i : I) :
    (M *ᵥ v) i = ∑ j : C, M i j.val * v j.val :=
  (Fintype.sum_of_injective (fun j : C => j.val) Subtype.val_injective _
    (fun j => M i j * v j) (fun j hj => by
      change M i j * v j = 0
      rw [h j (fun g => hj ⟨⟨j,g⟩,rfl⟩),mul_zero]) (fun _ => rfl)).symm

lemma rect_kernel (u : C → K) :
    u ∈ LinearMap.ker (rect M A C).mulVecLin ↔ Zeros M A (extend C u) := by
  rw [LinearMap.mem_ker,funext_iff]
  have he (i : A) : (M *ᵥ extend C u) i.val = (rect M A C).mulVecLin u i := by
    rw [row M (extend_on C u)]
    simp only [extend_sub]
    rfl
  exact ⟨fun h i hi => (he ⟨i,hi⟩).trans (h _),
    fun h i => (he i).symm.trans (h _ i.2)⟩

omit [Fintype I] in
lemma Free.square (h : Free F M A C) (e : A ≃ C) :
    Generic F (M.submatrix (fun i : A => i.val) (fun j : A => (e j).val)) :=
  AlgebraicIndependent.comp h (fun z : ↥A × ↥A => (z.1,e z.2))
    (fun _ _ t => Prod.ext (congrArg (@Prod.fst ↥A ↥C) t) (e.injective (congrArg (@Prod.snd ↥A ↥C) t)))

end Gross.Sweep
