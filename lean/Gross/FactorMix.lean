import Gross.RootCriterion
import Gross.FactorBatches

/-! Primitive elements for independent choices. We bound the orbit
of a single linear combination, also over every enlarged base. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open Exponential Factors
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {K : Type} [Field K] [CharZero K] {E D B : IntermediateField ℚ K}

open Finset Polynomial
variable {x y : K} {n m : ℕ}

structure Limit (E : IntermediateField ℚ K) (x : K) (n : ℕ) : Prop where
  alg : IsAlgebraic E x
  roots : ∃ s : Finset K, s.card ≤ n ∧ ∀ σ, Over E σ → σ x ∈ s

lemma limit_poly (p : Polynomial E) (hp : p ≠ 0) (h : aeval x p = 0)
    (hn : p.natDegree ≤ n) : Limit E x n := by
  let s := (p.aroots K).toFinset
  refine ⟨⟨p,hp,h⟩,s,(Multiset.toFinset_card_le _).trans ?_,?_⟩
  · unfold aroots
    exact (card_roots' _).trans (natDegree_map_le.trans hn)
  intro σ hσ
  have hs : σ x ∈ p.rootSet K :=
    rootSet_maps_to' (fun z => z) (baseAut hσ).toAlgHom (mem_rootSet.mpr ⟨hp,h⟩)
  rw [rootSet_def] at hs
  exact hs

lemma mix (hx : Limit E x n) (hy : Limit E y m) :
    ∃ a : ℕ, Limit E (x + (a : K)*y) (n*m) ∧
      ∀ σ, Over E σ → σ (x + (a : K)*y) = x + (a : K)*y → σ x = x ∧ σ y = y := by
  obtain ⟨s,hs,ha⟩ := hx.roots
  obtain ⟨t,ht,hb⟩ := hy.roots
  let u := s ×ˢ t
  let bad := u.image fun z => (x-z.1)/(z.2-y)
  obtain ⟨_,⟨a,rfl⟩,hn⟩ := (Set.infinite_range_of_injective
    (Nat.cast_injective (R := K))).exists_notMem_finset bad
  let f : K × K → K := fun z => z.1 + (a : K) * z.2
  refine ⟨a,⟨?_,u.image f,card_image_le.trans ?_,?_⟩,?_⟩
  · rw [alg_field]
    exact (known ℚ (E : Set K)).add_mem (alg_field.mp hx.alg)
      ((known ℚ (E : Set K)).mul_mem (natCast_mem _ _) (alg_field.mp hy.alg))
  · rw [show u = s ×ˢ t from rfl,card_product]
    exact Nat.mul_le_mul hs ht
  · intro σ h
    rw [map_add,map_mul,map_natCast]
    exact mem_image.mpr ⟨(σ x,σ y),mem_product.mpr ⟨ha σ h,hb σ h⟩,rfl⟩
  intro σ h e
  rw [map_add,map_mul,map_natCast] at e
  have q : σ y = y := by
    by_contra he
    apply hn
    refine mem_image.mpr ⟨(σ x,σ y),mem_product.mpr ⟨ha σ h,hb σ h⟩,?_⟩
    change (x-σ x)/(σ y-y) = (a : K)
    rw [div_eq_iff (sub_ne_zero.mpr he),mul_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm ((a : K) * σ y)]; exact e.symm)
  rw [q] at e
  exact ⟨add_right_cancel e,q⟩

variable {ι : Type} {z : ι → K} {d : ι → ℕ}

lemma primitive_batch (ha : ∀ i, Limit E (z i) (d i))
    (s : Finset ι) (hb : ∀ i ∈ s, z i ∈ B) :
    ∃ x ∈ B, Limit E x (∏ i ∈ s, d i) ∧
      ∀ σ, Over E σ → σ x = x → ∀ i ∈ s, σ (z i) = z i := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty]
    exact ⟨0,B.zero_mem,⟨isAlgebraic_zero,{0},by simp,by simp⟩,by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hl,he⟩ := ih (fun j h => hb j (mem_insert_of_mem h))
    obtain ⟨a,hx,hf⟩ := mix (ha i) hl
    rw [prod_insert hi]
    refine ⟨_,B.add_mem (hb _ (mem_insert_self i s)) (B.mul_mem (natCast_mem _ a) hy),hx,?_⟩
    intro σ h e j hj
    obtain ⟨u,v⟩ := hf σ h e
    rcases mem_insert.mp hj with rfl|hj
    · exact u
    exact he σ h v j hj

end Gross.LogTower
