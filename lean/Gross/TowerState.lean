import Gross.TowerPower

/-! Propagation of the relative count through a finite tower. The extension
at a step may also include any elements algebraic over the generated field. -/

noncomputable section
namespace Gross.LogTower

open scoped Classical
open AlgebraicIndependent Exponential
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {K : Type} [Field K] [CharZero K]
    {L : K → K} {x w : K} {E D : IntermediateField ℚ K}

lemma trans_known {U V : Set K} (h : U ⊆ (known ℚ V : Set K)) :
    known ℚ U ≤ known ℚ V := by
  change (known ℚ U : Set K) ⊆ (known ℚ V : Set K)
  rw [known_eq,known_eq]
  rw [known_eq] at h
  exact (matroid ℚ K).closure_subset_closure_of_subset_closure h

lemma alg_field : IsAlgebraic E w ↔ w ∈ known ℚ (E : Set K) := by
  have eq : IntermediateField.adjoin ℚ (E : Set K) = E :=
    le_antisymm (IntermediateField.adjoin_le_iff.mpr (Set.Subset.refl _))
      (IntermediateField.subset_adjoin ℚ _)
  change _ ↔ IsAlgebraic (Algebra.adjoin ℚ (E : Set K)) w
  rw [← IntermediateField.isAlgebraic_adjoin_iff,eq]

structure Step (E D : IntermediateField ℚ K) (w : K) : Prop where
  le : E ≤ D
  mem : w ∈ D
  upper : (D : Set K) ⊆ (known ℚ (insert w (E : Set K)) : Set K)

/-- A logarithm step or an inverse step, with one coordinate already present. -/
def Pair (L : K → K) (E : IntermediateField ℚ K) (x w : K) :=
  (x ∈ E ∧ L x = w) ∨ (L x ∈ E ∧ x = w)

structure State (L : K → K) (E : IntermediateField ℚ K) : Prop extends Constants L E where
  cert : ∃ (S : Type) (inst : Fintype S), letI := inst
    ∃ (y g : S → K), (∀ i, y i ≠ 0) ∧ Free L y ∧ (∀ i, y i ∈ E) ∧
      (∀ i, L (y i) ∈ E) ∧
      (E : Set K) ⊆ (known ℚ (base L ∪ Set.range g) : Set K)

lemma Constants.up (h : Constants L E) (e : E ≤ D) : Constants L D where
  alg := fun _ hx => e (h.alg hx)
  logs := fun _ hx => e (h.logs hx)

theorem initial (h : Constants L E) (e : (E : Set K) ⊆ (known ℚ (base L) : Set K)) :
    State L E := by
  let y : Empty → K := Empty.elim
  refine ⟨h,Empty,inferInstance,y,y,fun i => i.elim,?_,fun i => i.elim,
    fun i => i.elim,fun z hz => known_mono Set.subset_union_left (e hz)⟩
  intro J inst b _ hb
  rw [Fintype.linearIndependent_iff] at hb ⊢
  intro c hc
  rw [Fintype.sum_sum_type] at hc
  simp only [Fintype.sum_empty,add_zero] at hc
  exact Sum.rec (hb (fun j => c (.inl j)) hc) (fun i => i.elim)

theorem algebraic (h : State L E) (hw : IsAlgebraic E w) (e : Step E D w) :
    State L D := by
  obtain ⟨S,inst,y,g,hn,hf,hy,hl,he⟩ := h.cert
  letI := inst
  have h1 : insert w (E : Set K) ⊆ (known ℚ (E : Set K) : Set K) :=
    Set.insert_subset ((alg_field).mp hw) (fun _ hx => known_mem ℚ hx)
  exact ⟨h.toConstants.up e.le,S,inst,y,g,hn,hf,fun i => e.le (hy i),fun i => e.le (hl i),
    fun _ hz => trans_known he (trans_known h1 (e.upper hz))⟩

/-- One new independent logarithm consumes exactly one new generator. -/
lemma new_pair (H : Input L) {S : Type} [Fintype S] {y g : S → K}
    (he : (E : Set K) ⊆ (known ℚ (base L ∪ Set.range g) : Set K))
    (hy : ∀ i, y i ∈ E) (hl : ∀ i, L (y i) ∈ E)
    (hn : ∀ i, y i ≠ 0) (hx : x ≠ 0) (ha : Pair L E x w)
    (hf : Free L (more x y)) : Transcendental E w := by
  intro hw
  let W := known ℚ (base L ∪ Set.range g)
  have hw' : w ∈ W := trans_known he (alg_field.mp hw)
  have both : x ∈ W ∧ L x ∈ W := by
    rcases ha with ⟨hv,rfl⟩|⟨hv,rfl⟩
    · exact ⟨he hv,hw'⟩
    exact ⟨hw',he hv⟩
  have b := relative H (more_ne hx hn) hf
  have bad : Fintype.card (Option S) ≤ Fintype.card S := by
    apply b _ g
    rw [join_known]
    rintro ((_ | i)|(_ | i))
    · exact both.1
    · exact he (hy i)
    · exact both.2
    exact he (hl i)
  rw [Fintype.card_option] at bad
  omega

theorem analytic (H : Input L) (h : State L E) (e : Step E D w)
    (hx : x ≠ 0) (ha : Pair L E x w) :
    State L D ∧ (Transcendental E w ∨ ∃ n : ℤ, n ≠ 0 ∧ w^n ∈ E) := by
  obtain ⟨S,inst,y,g,hn,hf,hy,hl,he⟩ := h.cert
  letI := inst
  by_cases h' : Free L (more x y)
  · refine ⟨?_,Or.inl (new_pair H he hy hl hn hx ha h')⟩
    have both : x ∈ D ∧ L x ∈ D := by
      rcases ha with ⟨hv,rfl⟩|⟨hv,rfl⟩
      · exact ⟨e.le hv,e.mem⟩
      exact ⟨e.mem,e.le hv⟩
    refine ⟨h.toConstants.up e.le,Option S,inferInstance,more x y,more w g,more_ne hx hn,h',
      ?_,?_,?_⟩
    · rintro (_|i)
      · exact both.1
      exact e.le (hy i)
    · rintro (_|i)
      · exact both.2
      exact e.le (hl i)
    have hinc : base L ∪ Set.range g ⊆ base L ∪ Set.range (more w g) := by
      refine Set.union_subset_union_right _ ?_
      rintro _ ⟨i,rfl⟩
      exact ⟨some i,rfl⟩
    have hh : insert w (E : Set K) ⊆ (known ℚ (base L ∪ Set.range (more w g)) : Set K) :=
      Set.insert_subset (known_mem ℚ (Or.inr ⟨none,rfl⟩)) (fun _ hz => known_mono hinc (he hz))
    exact fun _ hz => trans_known hh (e.upper hz)
  obtain ⟨hm,hr⟩ := power_step H h.toConstants hn hf hy hl hx h'
  have ht : ∃ n : ℤ, n ≠ 0 ∧ w^n ∈ E := by
    rcases ha with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨1,one_ne_zero,by simpa using hm⟩
    exact hr
  refine ⟨algebraic h ?_ e,Or.inr ht⟩
  obtain ⟨n,nz,hn'⟩ := ht
  exact alg_field.mpr (of_zpow nz (known_mem ℚ hn'))

end Gross.LogTower
