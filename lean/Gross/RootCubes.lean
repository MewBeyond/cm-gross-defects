import Gross.RootFourier
import Gross.RootPair

/-! The unordered pair of Fourier cubes is invariant under every permutation of the block. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K]

open Equiv Equiv.Perm
variable {E : IntermediateField ℚ K} {x y z w : K}
    {α : Type} [DecidableEq α] {v : α → K} {i j k : α}

lemma in_triple {g : Perm α} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (h : ({i,j,k} : Finset α).map g.toEmbedding = {i,j,k}) :
    (g i = i ∧ g j = j ∧ g k = k) ∨ (g i = j ∧ g j = k ∧ g k = i) ∨
    (g i = k ∧ g j = i ∧ g k = j) ∨ (g i = i ∧ g j = k ∧ g k = j) ∨
    (g i = j ∧ g j = i ∧ g k = k) ∨ (g i = k ∧ g j = j ∧ g k = i) := by
  have hx (t : α) (ht : t ∈ ({i,j,k} : Finset α)) : g t = i ∨ g t = j ∨ g t = k := by
    have he : g t ∈ ({i,j,k} : Finset α) := by rw [← h];exact Finset.mem_map.mpr ⟨t,ht,rfl⟩
    simpa using he
  have ei := hx i (by simp)
  have ej := hx j (by simp)
  have ek := hx k (by simp)
  have xy := g.injective.ne hij
  have xz := g.injective.ne hik
  have yz := g.injective.ne hjk
  clear h hx
  grind

lemma swaps_cubes (hw : w^2+w+1 = 0) (hm : w ∈ E)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h : symmetric v {i,j,k} E) :
    Swaps E (coord w (v i) (v j) (v k) ^ 3) (coord w (v i) (v k) (v j) ^ 3) := by
  intro σ hσ
  obtain ⟨g,hg,he⟩ := h _ hσ
  have ee (a b c : α) :
      σ (coord w (v a) (v b) (v c)^3) = coord w (v (g a)) (v (g b)) (v (g c))^3 := by
    unfold coord
    rw [map_pow,map_add,map_add,map_mul,map_mul,map_pow,hσ _ hm,hg,hg,hg]
  rw [ee,ee]
  rcases in_triple hij hik hjk he with
    ⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩|⟨a,b,c⟩ <;> rw [a,b,c]
  · exact Or.inl ⟨rfl,rfl⟩
  · exact Or.inl ⟨cube_rotation hw _ _ _,cube_rotation' hw _ _ _⟩
  · exact Or.inl ⟨cube_rotation' hw _ _ _,cube_rotation hw _ _ _⟩
  · exact Or.inr ⟨rfl,rfl⟩
  · exact Or.inr ⟨cube_rotation' hw _ _ _,cube_rotation hw _ _ _⟩
  exact Or.inr ⟨cube_rotation hw _ _ _,cube_rotation' hw _ _ _⟩

lemma alg_coord (hw : w ∈ E) (hx : IsAlgebraic E x) (hy : IsAlgebraic E y)
    (hz : IsAlgebraic E z) : IsAlgebraic E (coord w x y z ^ 3) := by
  let T := known ℚ (E : Set K)
  have h : w ∈ T := known_mem ℚ hw
  exact alg_field.mpr (T.pow_mem (T.add_mem (T.add_mem (alg_field.mp hx)
    (T.mul_mem h (alg_field.mp hy))) (T.mul_mem (T.pow_mem h 2) (alg_field.mp hz))) 3)

lemma coord_mem (hw : w ∈ E) (hx : x ∈ E) (hy : y ∈ E) (hz : z ∈ E) :
    coord w x y z ∈ E :=
  E.add_mem (E.add_mem hx (E.mul_mem hw hy)) (E.mul_mem (E.toSubfield.pow_mem hw 2) hz)

lemma cube_two {a b : K} {B : IntermediateField ℚ K}
    (h : a^3 ∈ E) (h' : b^3 ∈ E) (he : E ≤ B) (ha : a ∈ B) (hb : b ∈ B) :
    ∃ D, PureTower E [0,0] D ∧ E ≤ D ∧ D ≤ B ∧ a ∈ D ∧ b ∈ D := by
  have ea := step_extend E a
  have eb := step_extend (extend E a) b
  refine ⟨_,.more (.radical 3 (by decide) ?_) (.more (.radical 3 (by decide) ?_) (.empty _)),
    ea.le.trans eb.le,extend_le (extend_le he ha) hb,eb.le ea.mem,eb.mem⟩
  · rw [← zpow_natCast] at h
    exact h
  rw [← zpow_natCast] at h'
  exact ea.le h'

end Gross.LogTower
