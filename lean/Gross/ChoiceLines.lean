import Gross.DecompositionLevels
import Gross.Grow

/-! Thin subspaces in a kernel with blocks of different dimensions. -/

noncomputable section
namespace Gross.Choice

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K I G : Type} [Field K] [AddCommGroup G] [Module K G]
    {E : I → Type} [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]

def Lines (U : Submodule K (Π i, E i)) : Prop :=
  ∀ i, ∃ w : E i, w ≠ 0 ∧ ∀ x ∈ U, Along K w (x i)

def col (π : (Π i, E i) →ₗ[K] G) (i : I) : E i →ₗ[K] G :=
  π.comp (LinearMap.single K E i)

def rows (π : (Π i, E i) →ₗ[K] G) (Y : Submodule K (Dual K G)) (i : I) :=
  Y.map (col π i).dualMap

def ProperRows (π : (Π i, E i) →ₗ[K] G) (Y : Submodule K (Dual K G)) : Prop :=
  ∀ i, finrank K (rows π Y i) < finrank K (E i)

def frame (K : Type) [Field K] [∀ i, Module K (E i)] (v : Π i, E i) :
    (I → K) →ₗ[K] (Π i, E i) where
  toFun c i := c i • v i
  map_add' c d := funext fun i => add_smul (c i) (d i) (v i)
  map_smul' a c := funext fun i => mul_smul a (c i) (v i)

lemma frame_injective {v : Π i, E i} (h : ∀ i, v i ≠ 0) :
    Injective (frame K v) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro c hc
  funext i
  exact (smul_eq_zero.mp (show c i • v i = 0 from congrFun hc i)).resolve_right (h i)

lemma frame_single (v : Π i, E i) (i : I) :
    frame K v (Pi.single i 1) = Pi.single i (v i) := by
  ext j
  change (Pi.single i 1 : I → K) j • v j = _
  by_cases h : j = i
  · subst j
    simp
  simp [Pi.single_eq_of_ne h]

lemma frames {U : Submodule K (Π i, E i)} (h : Lines U) :
    ∃ v : Π i, E i, (∀ i, v i ≠ 0) ∧ U ≤ LinearMap.range (frame K v) := by
  choose v hn hv using h
  refine ⟨v,hn,fun x hx => ?_⟩
  choose c hc using fun i => hv i x hx
  exact ⟨c,funext fun i => (hc i).symm⟩

lemma frame_sum [Fintype I] (π : (Π i, E i) →ₗ[K] G) (v : Π i, E i) (c : I → K) :
    π (frame K v c) = ∑ i, c i • col π i (v i) := by
  have e : frame K v c = ∑ i, c i • LinearMap.single K E i (v i) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp [frame]
    · intro i _ hi
      simp [Pi.single_eq_of_ne (Ne.symm hi)]
    simp
  rw [e,map_sum]
  simp [col]

lemma shrink {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (U : Submodule K V) (n : ℕ) (h : n ≤ finrank K U) :
    ∃ T : Submodule K V, T ≤ U ∧ finrank K T = n := by
  cases n with
  | zero => exact ⟨⊥,bot_le,by simp⟩
  | succ n =>
    obtain ⟨u,hu,hne⟩ := findOutside (S := (⊥ : Submodule K V)) (T := U) (by simpa using
      (show 0 < finrank K U by omega))
    obtain ⟨T,_,ht,hd⟩ := exact_subspace (by simpa using hne : u ≠ 0) hu n h
    exact ⟨T,ht,hd⟩

end Gross.Choice
