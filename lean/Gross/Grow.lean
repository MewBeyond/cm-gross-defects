import Gross.Pair

/-!
Construct subspaces over the original field.  In one step a designated
set of places stays zero, while each other place consumes at most one
linear condition.  The proof works with subspaces throughout.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

open Finset
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]

lemma cut_budget (f : V →ₗ[K] W) (S : Submodule K V) :
    finrank K S ≤ finrank K (S ⊓ LinearMap.ker f : Submodule K V) + finrank K W := by
  have a := S.finrank_sup_add_finrank_inf_eq (LinearMap.ker f)
  have b := f.finrank_range_add_finrank_ker
  have c := (S ⊔ LinearMap.ker f : Submodule K V).finrank_le
  have d := (LinearMap.range f).finrank_le
  omega

/-- Required number of undecided local conditions with r vectors to add. -/
def need (b r : ℕ) := b * (2^r - 1) + r

lemma need_next (b r : ℕ) :
    need b (r+1) + r = 2 * need b r + b + 1 := by
  have e : 2^(r+1) - 1 = 2 * (2^r - 1) + 1 := by
    have h : 1 ≤ 2^r := Nat.one_le_pow _ _ (by decide)
    rw [pow_succ]
    omega
  unfold need
  rw [e]
  ring

lemma need_le (b r : ℕ) : need b r ≤ need b (r+1) := by
  have h : r ≤ need b r := Nat.le_add_left _ _
  have := need_next b r
  omega

variable (L : ι → V →ₗ[K] K × K)

lemma reserve {U S : Submodule K V} (J : Finset ι)
    (h : finrank K U + 2 * #J < finrank K S) :
    ∃ x ∈ S, x ∉ U ∧ ∀ i ∈ J, L i x = 0 := by
  let f := LinearMap.pi (fun i : J => L i)
  have ht := cut_budget f S
  have eq : finrank K (J → K × K) = #J * 2 := by
    simp [Module.finrank_pi_fintype, Module.finrank_prod]
  change finrank K S ≤ finrank K (S ⊓ LinearMap.ker f : Submodule K V) +
    finrank K (J → K × K) at ht
  obtain ⟨x,hx,hout⟩ := findOutside (S := U) (T := S ⊓ LinearMap.ker f) (by omega)
  exact ⟨x,hx.1,hout,fun i hi =>
    congrFun (LinearMap.mem_ker.mp hx.2) (⟨i,hi⟩ : J)⟩

lemma extendOnce {U S : Submodule K V} (hUS : U ≤ S) (J : Finset ι)
    (hu : ∀ i ∈ J, ∀ y ∈ U, L i y = 0) {x : V} (hx : x ∈ S) (ho : x ∉ U) :
    ∃ T : Submodule K V, (U ⊔ K ∙ x) ≤ T ∧ T ≤ S ∧
      finrank K S ≤ finrank K T + #J ∧
      (∀ i ∈ J, ∃ w, ∀ z ∈ T, Along K w (L i z)) ∧
      finrank K (U ⊔ K ∙ x : Submodule K V) = finrank K U + 1 := by
  let f := LinearMap.pi (fun i : J => (cut (L i x)).comp (L i))
  have ha : ∀ z, z ∈ LinearMap.ker f ↔ ∀ i ∈ J, Along K (anchor (L i x)) (L i z) := by
    intro z
    rw [LinearMap.mem_ker,funext_iff]
    exact ⟨fun h i hi => cut_eq.mp (h ⟨i,hi⟩),fun h i => cut_eq.mpr (h i i.2)⟩
  have hne : x ≠ 0 := fun e => ho (e.symm ▸ U.zero_mem)
  refine ⟨S ⊓ LinearMap.ker f, le_inf (sup_le hUS ((span_singleton_le_iff_mem _ _).mpr hx))
    (sup_le ?_ ((span_singleton_le_iff_mem _ _).mpr ((ha x).mpr fun _ _ => anchor_along _))),
    inf_le_left, ?_, fun i hi => ⟨_,fun z hz => (ha z).mp hz.2 i hi⟩,?_⟩
  · intro y hy
    exact (ha y).mpr fun i hi => ⟨0,by rw [hu i hi y hy,zero_smul]⟩
  · simpa [f] using cut_budget f S
  · have hlt : U < U ⊔ K ∙ x := lt_of_le_not_ge le_sup_left
      (fun h => ho ((span_singleton_le_iff_mem _ _).mp (le_trans le_sup_right h)))
    have e := U.finrank_sup_add_finrank_inf_eq (K ∙ x)
    rw [finrank_span_singleton hne] at e
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega

theorem grow (b r : ℕ) (J : Finset ι) (U S : Submodule K V)
    (hUS : U ≤ S) (hu : ∀ i ∈ J, ∀ y ∈ U, L i y = 0)
    (hm : need b r ≤ #J) (hn : #J + finrank K U + r ≤ finrank K S + b + 1) :
    ∃ D : Submodule K V, U ≤ D ∧ D ≤ S ∧ finrank K D = finrank K U + r ∧
      ∀ i ∈ J, ∃ w, ∀ x ∈ D, Along K w (L i x) := by
  classical
  induction r generalizing J U S with
  | zero =>
    exact ⟨U,le_rfl,hUS,rfl,fun i hi => ⟨0,fun x hx => (along_zero _).mpr (hu i hi x hx)⟩⟩
  | succ r ih =>
    obtain ⟨Q,hQ,hq⟩ := Finset.exists_subset_card_eq ((need_le b r).trans hm)
    obtain ⟨x,hx,ho,hkill⟩ := reserve L (U := U) (S := S) Q (by
      have := need_next b r
      omega)
    obtain ⟨T,hUT,hT,hsize,hcut,he⟩ := extendOnce L hUS (J \ Q)
      (fun i hi => hu i (mem_sdiff.mp hi).1) hx ho
    have hk : ∀ i ∈ Q, ∀ y ∈ U ⊔ K ∙ x, L i y = 0 := by
      intro i hi
      have hsub : (U ⊔ K ∙ x) ≤ LinearMap.ker (L i) :=
        sup_le (fun y hy => LinearMap.mem_ker.mpr (hu i (hQ hi) y hy))
          ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr (hkill i hi)))
      exact fun _ hy => LinearMap.mem_ker.mp (hsub hy)
    rw [card_sdiff_of_subset hQ] at hsize
    have hcard := Finset.card_le_card hQ
    obtain ⟨D,hUD,hDT,hd,hthin⟩ := ih Q _ T hUT hk hq.ge (by omega)
    refine ⟨D,le_trans le_sup_left hUD,hDT.trans hT,by omega,?_⟩
    intro i hi
    by_cases hit : i ∈ Q
    · exact hthin i hit
    obtain ⟨w,hw⟩ := hcut i (mem_sdiff.mpr ⟨hi,hit⟩)
    exact ⟨w,fun z hz => hw z (hDT hz)⟩

theorem thin_exists [Fintype ι] (b k : ℕ)
    (hm : need b k ≤ Fintype.card ι)
    (hn : Fintype.card ι + k ≤ finrank K V + b + 1) :
    ∃ U : Submodule K V, finrank K U = k ∧ Thin L U := by
  obtain ⟨U,_,_,hd,ht⟩ := grow L b k univ ⊥ ⊤ bot_le
    (by simp) (by simpa using hm) (by simpa using hn)
  exact ⟨U,by simpa using hd, fun i => ht i (mem_univ _)⟩

end Gross
