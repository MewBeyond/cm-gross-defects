import Gross.Grow
import Gross.Stair

/-!
The relaxed local equations give the exact closure test for positive
defect. The fibre keeps both equations at a zero local vector.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
variable (L : ι → V →ₗ[K] K × K)

def wedge : V →ₗ[K] V →ₗ[K] (ι → K) where
  toFun x := LinearMap.pi (fun i =>
    ((L i x).1 • LinearMap.snd K K K - (L i x).2 • LinearMap.fst K K K).comp (L i))
  map_add' x y := by
    ext z i
    simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.snd_apply,LinearMap.fst_apply,smul_eq_mul,
      map_add,Prod.fst_add,Prod.snd_add,LinearMap.add_apply,Pi.add_apply]
    ring
  map_smul' a x := by
    ext z i
    simp only [LinearMap.pi_apply,LinearMap.comp_apply,LinearMap.sub_apply,
      LinearMap.smul_apply,LinearMap.snd_apply,LinearMap.fst_apply,smul_eq_mul,
      map_smul,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,RingHom.id_apply]
    ring

abbrev relaxed (x : V) := LinearMap.ker (wedge L x)

def exceptional : Set V := {x | x ≠ 0 ∧ 2 ≤ finrank K (fiber L x)}

variable {L} {x y : V}

lemma mem_relaxed : y ∈ relaxed L x ↔
    ∀ i, (L i x).1 * (L i y).2 = (L i x).2 * (L i y).1 := by
  rw [LinearMap.mem_ker,funext_iff]
  exact forall_congr' fun _ => sub_eq_zero

lemma relax (L : ι → V →ₗ[K] K × K) (x : V) : fiber L x ≤ relaxed L x :=
  fun _ h => mem_relaxed.mpr fun i => cross (h i)

lemma relaxed_mono (h : y ∈ fiber L x) : relaxed L x ≤ relaxed L y := by
  intro z hz
  apply mem_relaxed.mpr
  intro i
  obtain ⟨a,he⟩ := h i
  rw [he]
  simp only [Prod.smul_fst,Prod.smul_snd,smul_eq_mul,mul_assoc,mem_relaxed.mp hz i]

lemma exact_away (h : ∀ i, L i x ≠ 0) : fiber L x = relaxed L x :=
  le_antisymm (relax L x) fun _ hy i => of_cross (h i) (mem_relaxed.mp hy i)

lemma span_thin (h : y ∈ relaxed L x) : Thin L ((K ∙ x) ⊔ (K ∙ y)) := by
  intro i
  have hu : ∃ w, Along K w (L i x) ∧ Along K w (L i y) := by
    by_cases hi : L i x = 0
    · exact ⟨L i y,⟨0,hi.trans (zero_smul K _).symm⟩,.refl _⟩
    exact ⟨L i x,.refl _,of_cross hi (mem_relaxed.mp h i)⟩
  obtain ⟨w,hx,hy⟩ := hu
  have hf : (K ∙ x) ⊔ (K ∙ y) ≤ (K ∙ w).comap (L i) :=
    sup_le ((span_singleton_le_iff_mem _ _).mpr (along_span.mp hx))
      ((span_singleton_le_iff_mem _ _).mpr (along_span.mp hy))
  exact ⟨w,fun _ hz => along_span.mpr (hf hz)⟩

lemma two_span [FiniteDimensional K V] (hx : x ≠ 0) (hy : ¬ Along K x y) :
    2 ≤ finrank K ((K ∙ x) ⊔ (K ∙ y) : Submodule K V) := by
  have h : (K ∙ x) < ((K ∙ x) ⊔ (K ∙ y)) := lt_of_le_not_ge le_sup_left
    (fun e => hy (along_span.mpr ((span_singleton_le_iff_mem _ _).mp (le_trans le_sup_right e))))
  have he := Submodule.finrank_lt_finrank_of_lt h
  rw [finrank_span_singleton hx] at he
  exact he

def OnThin (L : ι → V →ₗ[K] K × K) (x : V) (k : ℕ) : Prop :=
  ∃ U : Submodule K V, x ∈ U ∧ Thin L U ∧ k ≤ finrank K U

variable [FiniteDimensional K V]

theorem wedge_test (hx : x ≠ 0) : 2 ≤ finrank K (relaxed L x) ↔ OnThin L x 2 := by
  constructor
  · intro h
    obtain ⟨y,hy,hout⟩ := findOutside (S := K ∙ x) (T := relaxed L x)
      (by rw [finrank_span_singleton hx]; omega)
    exact ⟨_,Submodule.mem_sup_left (mem_span_singleton_self x),span_thin hy,
      two_span hx (fun he => hout (along_span.mp he))⟩
  · rintro ⟨U,hx',ht,h⟩
    refine h.trans (finrank_mono ?_)
    intro y hy
    apply mem_relaxed.mpr
    intro i
    obtain ⟨w,hw⟩ := ht i
    by_cases hi : L i x = 0
    · simp [hi]
    exact cross (((hw x hx').swap hi).trans (hw y hy))

theorem OnThin.cofinite [Infinite K] [Finite ι] (h : OnThin L x 2) (hx : x ≠ 0) :
    ∃ y, ¬ Along K x y ∧ {a : K | x + a • y ∉ exceptional L}.Finite := by
  obtain ⟨y,hy,hout⟩ := findOutside (S := K ∙ x) (T := relaxed L x)
    (by rw [finrank_span_singleton hx]; exact (wedge_test hx).mpr h)
  have hn : ¬ Along K x y := fun he => hout (along_span.mp he)
  let U : Submodule K V := (K ∙ x) ⊔ (K ∙ y)
  have hxx : x ∈ U := Submodule.mem_sup_left (mem_span_singleton_self x)
  have hyy : y ∈ U := Submodule.mem_sup_right (mem_span_singleton_self y)
  have hd : 2 ≤ finrank K U := two_span hx hn
  have H : ∀ i, {a : K | (L i x ≠ 0 ∨ L i y ≠ 0) ∧ L i (x+a • y) = 0}.Finite := by
    intro i
    by_cases hi : L i x ≠ 0 ∨ L i y ≠ 0
    · exact (avoid_zero (K := K) hi).subset (fun a ha => by simpa using ha.2)
    simp [hi]
  refine ⟨y,hn,((Set.finite_iUnion H).union
    (avoid_zero (K := K) (x := x) (y := y) (Or.inl hx))).subset ?_⟩
  intro a ha
  by_contra bad
  apply ha
  refine ⟨fun e => bad (Or.inr e),hd.trans (finrank_mono ?_)⟩
  intro z hz i
  by_cases he : L i (x + a • y) = 0
  · have hxy : ¬ (L i x ≠ 0 ∨ L i y ≠ 0) := fun t =>
      bad (Or.inl (Set.mem_iUnion.mpr ⟨i,t,he⟩))
    push_neg at hxy
    have hz' : U ≤ LinearMap.ker (L i) :=
      sup_le ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hxy.1))
        ((span_singleton_le_iff_mem _ _).mpr (LinearMap.mem_ker.mpr hxy.2))
    exact ⟨0,(LinearMap.mem_ker.mp (hz' hz)).trans (zero_smul K _).symm⟩
  obtain ⟨_,hw⟩ := span_thin hy i
  exact ((hw _ (U.add_mem hxx (U.smul_mem a hyy))).swap he).trans (hw z hz)

end Gross
