import Gross.FactorQuartic
import Gross.RootPolynomial

/-! One alternating action on each block of five labels. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential Factors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K] {E D B : IntermediateField ℚ K}

open Equiv
variable {ι : Type}

def fibrePerm (i : ι) (g : Perm (Fin 5)) : Perm (ι × Fin 5) where
  toFun p := (p.1, if p.1 = i then g p.2 else p.2)
  invFun p := (p.1, if p.1 = i then g.symm p.2 else p.2)
  left_inv := by
    rintro ⟨j,y⟩
    by_cases h : j = i <;> simp [h]
  right_inv := by
    rintro ⟨j,y⟩
    by_cases h : j = i <;> simp [h]

lemma perm_apply (i j : ι) (g : Perm (Fin 5)) (y : Fin 5) :
    fibrePerm i g (j,y) = (j,if j = i then g y else y) := rfl

def block (i : ι) : alternatingGroup (Fin 5) →* Perm (ι × Fin 5) where
  toFun g := fibrePerm i g.val
  map_one' := by
    apply Equiv.ext
    rintro ⟨j,y⟩
    simp [perm_apply]
  map_mul' := by
    intro f g
    apply Equiv.ext
    rintro ⟨j,y⟩
    by_cases h : j = i <;> simp [perm_apply,h]

lemma block_action (i j : ι) (g : alternatingGroup (Fin 5)) (y : Fin 5) :
    block i g (j,y) = (j,if j = i then g.val y else y) := rfl

lemma block_injective (i : ι) : Function.Injective (block i) := by
  intro f g h
  apply Subtype.ext
  apply Equiv.ext
  intro y
  have he := congrArg (fun u : Perm (ι × Fin 5) => (u (i,y)).2) h
  simpa only [block_action,if_true] using he

theorem five_family (ι : Type) :
    Family (fun i : ι => (block i).range) (fun _ => 5) := by
  refine ⟨fun i => quintic_weight (block_injective i),?_⟩
  intro i j h
  rintro _ ⟨f,rfl⟩ _ ⟨g,rfl⟩
  apply Equiv.ext
  rintro ⟨k,y⟩
  by_cases e : k = i
  · subst k
    simp [Perm.mul_apply,block_action,h]
  simp [Perm.mul_apply,block_action,e]

lemma block_moves (i : ι) (a : Fin 5) :
    ∃ g ∈ (block i).range, g (i,a) ≠ (i,a) := by
  obtain ⟨g,hg⟩ := Permutation.movable (by simp) a
  exact ⟨block i g,⟨g,rfl⟩,by simp [block_action,hg]⟩

variable {v : ι × Fin 5 → K} [Fintype ι]

def ClosedBlocks (E : IntermediateField ℚ K) (v : ι × Fin 5 → K) : Prop :=
  ∀ i, Stable E (fun y => v (i,y))

omit [Fintype ι] in
lemma five_limits (h : ClosedBlocks E v) (ha : ∀ a, IsAlgebraic E (v a))
    (j : ι → Fin 5) (i : ι) : Limit E (v (i,j i)) 5 := by
  let s := (Finset.univ : Finset (Fin 5)).image (fun a => v (i,a))
  refine ⟨ha _,s,Finset.card_image_le.trans (by simp),?_⟩
  intro σ he
  obtain ⟨g,hg⟩ := h i σ he
  exact Finset.mem_image.mpr ⟨g (j i),Finset.mem_univ _,(hg (j i)).symm⟩

theorem five_choices [IsAlgClosed K]
    {p : ℕ} {val : K → ℚ} {ex L : K → K}
    (hd : DiskLaws p val ex L) (ps : Numerical p val ex)
    (h : Constants L E) (he : (E : Set K) ⊆ (known ℚ (base L) : Set K))
    (ha : ∀ a, IsAlgebraic E (v a)) (hi : Function.Injective v)
    (hc : ClosedBlocks E v) (hg : ∀ i, (block i).range ≤ groupOf v E)
    (j : ι → Fin 5) (s : Finset ι) (budget : List ℕ) :
    Obtain L E (fun i => v (i,j i)) s budget ↔ s.card ≤ room 5 budget := by
  exact (batch_criterion (j := fun i => (i,j i)) hd ps h he ha hi
    (five_family ι) hg (fun i => block_moves i (j i)) (five_limits hc ha j)
    s budget).trans (uniform s budget (by decide : 1 < 5))

end Gross.LogTower
