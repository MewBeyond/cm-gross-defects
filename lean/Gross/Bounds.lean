import Gross.Columns
import Gross.Support

/-! Two counts on the same rectangular array. The second saves the
coefficients of one column using the character itself. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

open Finset

variable {K F S Z : Type} [Field K] [Field F] [Algebra F K]
  [Fintype S] [Fintype Z]

/-- Entrywise independence, including all entries of the extra rows. -/
def Generic {T : Type} (F : Type) [Field F] [Algebra F K] (A : Matrix T S K) :=
  AlgebraicIndependent F (fun ij : T × S => A ij.1 ij.2)

variable (B : Matrix (S ⊕ Z) S K) (d : S → K)

def shift : Matrix (S ⊕ Z) S K := Matrix.of fun i j =>
  B i j - if i = Sum.inl j then d j else 0

omit [Fintype Z] in
lemma shift_eq : (shift B d).mulVecLin = B.mulVecLin - target d := by
  apply LinearMap.ext
  intro v
  ext i
  change (∑ j, (B i j - if i = Sum.inl j then d j else 0) * v j) =
    (∑ j, B i j * v j) - target (Z := Z) d v i
  simp_rw [sub_mul,sum_sub_distrib]
  cases i <;> simp [target,ite_mul]

omit [Fintype S] [Fintype Z] in
lemma unshift (W : Subfield K) (hd : ∀ i, d i ∈ W)
    (hm : ∀ i j, shift B d i j ∈ W) (i : S ⊕ Z) (j : S) : B i j ∈ W := by
  have h := hm i j
  change B i j - (if i = Sum.inl j then d j else 0) ∈ W at h
  have t : (if i = Sum.inl j then d j else 0) ∈ W := by
    split
    · exact hd _
    · exact W.zero_mem
  simpa using W.add_mem h t

omit [Fintype Z] in
lemma shift_size : (shift B d).rank + finrank K (solution B d) = Fintype.card S := by
  have h := (shift B d).mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi] at h
  rw [Matrix.rank,shift_eq,solution]
  rwa [shift_eq] at h

/-- No choice of the diagonal may produce a kernel without paying its
full rectangular codimension in the diagonal parameters. -/
theorem diagonal_cost (h : Generic F B) :
    let k := finrank K (solution B d)
    Costs F d (k * (k + Fintype.card Z)) := by
  let M := shift B d
  obtain ⟨J,inst,f,c,hf,hj,hc⟩ := columns M
  letI := inst
  have he := spare_count hf
  have hn : Fintype.card J + finrank K (solution B d) = Fintype.card S :=
    by rw [hj]; exact shift_size B d
  apply account h d (packageCols M f c (spare f))
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe]
    rw [show #(spare f) = finrank K (solution B d) by omega,← hn]
    exact le_of_eq (by ring)
  · intro W hd hw j
    exact unshift B d W hd (fun i k => unpack M f c hc _ W hw k id i) j.1 j.2

theorem square_budget (h : Generic F B) :
    let k := finrank K (solution B d)
    k * (k + Fintype.card Z) ≤ Fintype.card S :=
  (diagonal_cost B d h).card

/-- Even allowing a common rescaling of the character, many parameters
are needed to describe a direction with a large kernel. -/
theorem joint_cost (h : Generic F B)
    (v : S → K) (hv : v ∈ solution B d) (hne : ∀ j, v j ≠ 0)
    (pos : 1 ≤ finrank K (solution B d)) :
    let k := finrank K (solution B d)
    Costs F (Sum.elim d v) (Fintype.card S + k * (k + Fintype.card Z - 1)) := by
  let M := shift B d
  obtain ⟨J,inst,f,c,hf,hj,hc⟩ := columns M
  letI := inst
  have he := spare_count hf
  have hn : Fintype.card J + finrank K (solution B d) = Fintype.card S :=
    by rw [hj]; exact shift_size B d
  have hp : (spare f).Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨j,hj'⟩ := hp
  have hv' : M.mulVecLin v = 0 := by
    rw [show M = shift B d from rfl,shift_eq]
    exact LinearMap.mem_ker.mp hv
  apply account h (Sum.elim d v) (packageCols M f c ((spare f).erase j))
  · simp only [Fintype.card_prod,Fintype.card_sum,Fintype.card_coe]
    have e : #((spare f).erase j) + 1 = finrank K (solution B d) := by
      rw [Finset.card_erase_of_mem hj']
      omega
    rw [← hn,← e, show #((spare f).erase j) + 1 + Fintype.card Z - 1 =
      #((spare f).erase j) + Fintype.card Z by omega]
    exact le_of_eq (by ring)
  · intro W ht hw i
    exact unshift B d W (fun a => ht (.inl a))
      (unpack_drop M f c hc v hv' j (hne j) W (fun a => ht (.inr a)) hw) i.1 i.2

theorem direction_cost (h : Generic F B)
    (v : S → K) (hv : v ∈ solution B d) (hne : ∀ j, v j ≠ 0)
    (pos : 1 ≤ finrank K (solution B d)) :
    let k := finrank K (solution B d)
    Costs F v (k * (k + Fintype.card Z - 1)) := by
  dsimp only
  intro H _ g hg
  let f : S ⊕ H → K := Sum.elim d g
  have inc : Set.range g ⊆ Set.range f := by
    rintro _ ⟨j,rfl⟩
    exact ⟨.inr j,rfl⟩
  have e := joint_cost B d h v hv hne pos _ f (by
    rintro (i|j)
    · exact known_mem F ⟨.inl i,rfl⟩
    · exact known_mono inc (hg j))
  rw [Fintype.card_sum] at e
  exact Nat.le_of_add_le_add_left e

end Gross
