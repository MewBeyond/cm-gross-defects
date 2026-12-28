import Gross.Pencil

/-! Cutting a localization fibre by one of its nonzero local lines.
The dimension goes down by exactly one. This uses no regulator theorem. -/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup W] [Module K W] {L : ι → V →ₗ[K] W} {x y : V}

def Separates (L : ι → V →ₗ[K] W) := ∀ x, (∀ i, L i x = 0) → x = 0

lemma nested (h : y ∈ fiber L x) : fiber L y ≤ fiber L x :=
  fun _ hz i => (h i).trans (hz i)

lemma same_on_line (h : Along K x y) : y ∈ fiber L x := along_span.mp h |> line_le L x

lemma fiber_zero (h : Separates L) : fiber L 0 = ⊥ := by
  apply eq_bot_iff.mpr
  intro v hv
  exact h v (fun i => by simpa using hv i)

lemma local_cuts {S : Submodule K V} (h : S ≤ fiber L x) (i : ι)
    (hx : x ∈ S) :
    LinearMap.range ((L i).comp S.subtype) = K ∙ L i x := by
  apply le_antisymm
  · rintro _ ⟨y,rfl⟩
    exact along_span.mp (h y.2 i)
  · exact (span_singleton_le_iff_mem _ _).mpr ⟨⟨x,hx⟩,rfl⟩

variable [FiniteDimensional K V] [Finite ι] [Infinite K]

/-- The codimension-one flat is itself an entire localization fibre. -/
theorem step (h : Separates L) (hx : x ≠ 0) (hd : 2 ≤ finrank K (fiber L x)) :
    ∃ y ≠ 0, y ∈ fiber L x ∧ finrank K (fiber L y) + 1 = finrank K (fiber L x) := by
  obtain ⟨i,hi⟩ : ∃ i, L i x ≠ 0 := by
    by_contra! hn
    exact hx (h x hn)
  let S := fiber L x
  let f := (L i).comp S.subtype
  let inc := S.subtype.comp (LinearMap.ker f).subtype
  let T := LinearMap.range inc
  have hr : LinearMap.range f = K ∙ L i x := local_cuts le_rfl i (self_mem L x)
  have ht : finrank K T + 1 = finrank K (fiber L x) := by
    have hc := f.finrank_range_add_finrank_ker
    rw [hr,finrank_span_singleton hi,add_comm] at hc
    have hi' : Function.Injective inc := Subtype.val_injective.comp Subtype.val_injective
    rw [show T = LinearMap.range inc from rfl,LinearMap.finrank_range_of_inj hi']
    exact hc
  have hm (v : V) : v ∈ T ↔ v ∈ S ∧ L i v = 0 := by
    constructor
    · rintro ⟨w,rfl⟩
      exact ⟨w.val.2,LinearMap.mem_ker.mp w.2⟩
    · rintro ⟨hv,he⟩
      exact ⟨⟨⟨v,hv⟩,LinearMap.mem_ker.mpr he⟩,rfl⟩
  have ht' : Thin L T := fun j => ⟨L j x,fun v hv => ((hm v).mp hv).1 j⟩
  obtain ⟨y,hy,hny,hle⟩ := ht'.realize (by omega)
  obtain ⟨hys,hiy⟩ := (hm y).mp hy
  have he : fiber L y = T := by
    refine le_antisymm (fun v hv => (hm v).mpr ⟨nested hys hv,?_⟩) hle
    have hiy' := hv i
    rw [hiy] at hiy'
    exact (along_zero _).mp hiy'
  exact ⟨y,hny,hys,by rwa [he]⟩

theorem descend (h : Separates L) (hx : x ≠ 0) (m n : ℕ) (hm : 1 ≤ m)
    (he : finrank K (fiber L x) = m + n) :
    ∃ y ≠ 0, y ∈ fiber L x ∧ finrank K (fiber L y) = m := by
  induction n generalizing x with
  | zero => exact ⟨x,hx,self_mem L x,by omega⟩
  | succ n ih =>
    obtain ⟨z,hz,hzx,hd⟩ := step h hx (by omega)
    obtain ⟨v,hv,hvz,hv'⟩ := ih hz (by omega)
    exact ⟨v,hv,nested hzx hvz,hv'⟩

omit [FiniteDimensional K V] [Infinite K] in
/-- In the pencil with point at infinity y every finite parameter but
finitely many has the full original fibre. -/
theorem same_generic (hy : y ∈ fiber L x) :
    {a : K | fiber L (x + a • y) ≠ fiber L x}.Finite := by
  apply (fiber_extend (le_refl (fiber L x)) hy).subset
  intro a ha he
  exact ha (le_antisymm (nested ((fiber L x).add_mem
    (self_mem L x) ((fiber L x).smul_mem a hy))) he)

def Jump (L : ι → V →ₗ[K] W) (x y : V) (r m : ℕ) : Prop :=
  x ≠ 0 ∧ y ≠ 0 ∧ ¬ Along K x y ∧ y ∈ fiber L x ∧
  defect L x = r ∧ defect L y = m ∧
  (∀ a b : K, Along K (x + a • y) (x + b • y) → a = b) ∧
  {a : K | fiber L (x + a • y) ≠ fiber L x}.Finite

theorem staircase (h : Separates L) (hx : x ≠ 0) (m : ℕ) (hm : m < defect L x) :
    ∃ y, Jump L x y (defect L x) m := by
  obtain ⟨y,hy,hmem,he⟩ := descend h hx (m+1) (defect L x - m) (by omega)
    (by rw [size_fiber L hx]; omega)
  have hn : ¬ Along K x y := by
    intro ha
    have ht := finrank_mono (nested (same_on_line (L := L) (ha.swap hy)))
    rw [size_fiber L hx] at ht
    omega
  exact ⟨y,hx,hy,hn,hmem,rfl,by rw [defect,he,Nat.add_sub_cancel],
    distinct_line hx hn, same_generic hmem⟩

end Gross
