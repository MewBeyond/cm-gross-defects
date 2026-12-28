import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.QuotientGroup.Basic

/-! Finite lifting from coinvariants. The proof uses orbit counting,
with no freeness or semisimplicity of the module. -/

noncomputable section
namespace Gross.Layer

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Function MulAction
variable {p : ℕ} [hp : Fact p.Prime] {G A : Type} [Group G]
  [AddCommGroup A] [DistribMulAction G A]

def displacement (A : Type) [AddCommGroup A] [DistribMulAction G A] (g : G) : A →+ A :=
  DistribSMul.toAddMonoidHom A g - AddMonoidHom.id A

abbrev classesOf (A : Type) [AddCommGroup A] [DistribMulAction G A] (g : G) :=
  A ⧸ (displacement A g).range

variable [Finite A] {n : ℕ}

theorem test_zero (hG : IsPGroup p G) (hA : Nat.card A = p^n) (g : G)
    (h : Surjective (displacement A g)) : Subsingleton A := by
  rcases subsingleton_or_nontrivial A with e|e
  · exact e
  have hn : n ≠ 0 := by
    intro hn
    rw [hn,pow_zero] at hA
    exact Finite.one_lt_card.ne' hA
  have h₀ : (0 : A) ∈ fixedPoints G A := fun t => smul_zero t
  obtain ⟨x,hx,ne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (by rw [hA]; exact dvd_pow_self _ hn) h₀
  have hi : Injective (displacement A g) := Finite.injective_iff_surjective.mpr h
  exact (ne (hi (by rw [map_zero]; change 0 = g • x - x; rw [hx g,sub_self]))).elim

theorem detect_zero (hG : IsPGroup p G) (hA : Nat.card A = p^n) (g : G)
    (h : Subsingleton (classesOf A g)) : Subsingleton A := by
  apply test_zero hG hA g
  intro a
  exact (QuotientAddGroup.eq_zero_iff (N := (displacement A g).range) a).mp
    (h.elim _ _)

def onQuotient (N : AddSubgroup A) (hs : ∀ (s : G) a, a ∈ N → s • a ∈ N) :
    DistribMulAction G (A ⧸ N) :=
  let f := fun s : G => QuotientAddGroup.map N N (DistribSMul.toAddMonoidHom A s)
    (fun a h => hs s a h)
  { smul := fun s x => f s x
    one_smul := fun x => QuotientAddGroup.induction_on x (fun a => by
      change (↑((1 : G) • a) : A ⧸ N) = ↑a
      rw [one_smul])
    mul_smul := fun s t x => QuotientAddGroup.induction_on x (fun a => by
      change (↑((s*t) • a) : A ⧸ N) = ↑(s • (t • a))
      rw [mul_smul])
    smul_zero := fun s => map_zero (f s)
    smul_add := fun s x y => map_add (f s) x y }

/-- Any set generating modulo the differences generates under the action. -/
theorem lift_stable (hG : IsPGroup p G) (hA : Nat.card A = p^n) (g : G)
    (N : AddSubgroup A) (hs : ∀ (s : G) a, a ∈ N → s • a ∈ N)
    (h : ∀ a, ∃ x ∈ N, a-x ∈ (displacement A g).range) : N = ⊤ := by
  letI := onQuotient N hs
  obtain ⟨m,_,hm⟩ := (Nat.dvd_prime_pow hp.out).mp
    (show Nat.card (A ⧸ N) ∣ p^n from hA ▸ N.card_quotient_dvd_card)
  have hq : Subsingleton (A ⧸ N) := by
    refine test_zero hG hm g ?_
    intro v
    obtain ⟨a,rfl⟩ := QuotientAddGroup.mk'_surjective N v
    obtain ⟨x,hx,b,hb⟩ := h a
    refine ⟨QuotientAddGroup.mk' N b,?_⟩
    have he : displacement (A ⧸ N) g (QuotientAddGroup.mk' N b) =
        QuotientAddGroup.mk' N (displacement A g b) := (map_sub (QuotientAddGroup.mk' N) (g • b) b).symm
    rw [he,hb,map_sub,show QuotientAddGroup.mk' N x = 0 from
      (QuotientAddGroup.eq_zero_iff x).mpr hx,sub_zero]
  exact eq_top_iff.mpr fun a _ => (QuotientAddGroup.eq_zero_iff a).mp (hq.elim _ _)

theorem generate (hG : IsPGroup p G) (hA : Nat.card A = p^n) (g : G)
    (h : IsAddCyclic (classesOf A g)) :
    ∃ x : A, AddSubgroup.closure (orbit G x) = ⊤ := by
  let π := QuotientAddGroup.mk' (displacement A g).range
  obtain ⟨u,hu⟩ := IsAddCyclic.exists_generator (α := classesOf A g)
  obtain ⟨x,hx⟩ := QuotientAddGroup.mk'_surjective (displacement A g).range u
  let N := AddSubgroup.closure (orbit G x)
  refine ⟨x,lift_stable hG hA g N ?_ ?_⟩
  · intro s a ha
    have e : N ≤ N.comap (DistribSMul.toAddMonoidHom A s) := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨t,rfl⟩
      exact AddSubgroup.subset_closure (show s • (t • x) ∈ orbit G x from
        ⟨s*t,mul_smul s t x⟩)
    exact e ha
  · intro a
    obtain ⟨m,hm⟩ := hu (π a)
    have hx' : x ∈ N := AddSubgroup.subset_closure ⟨1,one_smul _ _⟩
    refine ⟨m • x,N.zsmul_mem hx' m,(QuotientAddGroup.eq_zero_iff _).mp ?_⟩
    change π (a - m • x) = 0
    change π x = u at hx
    change m • u = π a at hm
    rw [map_sub,map_zsmul,hx,hm,sub_self]

end Gross.Layer
