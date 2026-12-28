import Gross.LayerAction

/-! A finite p-group module is zero if all coinvariants vanish. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open MulAction

variable {p : ℕ} [hp : Fact p.Prime] {G A : Type} [Group G]
  [AddCommGroup A] [DistribMulAction G A]

def aug (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] : AddSubgroup A :=
  AddSubgroup.closure {x | ∃ (g : G) (y : A), x = g • y - y}

def fixed (G A : Type) [Group G] [AddCommGroup A] [DistribMulAction G A] : AddSubgroup A where
  carrier := fixedPoints G A
  zero_mem' g := smul_zero g
  add_mem' := by
    intro x y hx hy g
    rw [smul_add,hx g,hy g]
  neg_mem' := by
    intro x hx g
    rw [smul_neg,hx g]

lemma pass_down (N : AddSubgroup A) (hs : ∀ (s : G) a, a ∈ N → s • a ∈ N)
    (h : ∀ x, x ∈ aug G A) :
    letI := Layer.onQuotient N hs
    ∀ x, x ∈ aug G (A ⧸ N) := by
  letI := Layer.onQuotient N hs
  let π := QuotientAddGroup.mk' N
  have hl : aug G A ≤ (aug G (A ⧸ N)).comap π := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨g,y,rfl⟩
    change π (g • y - y) ∈ aug G (A ⧸ N)
    rw [map_sub]
    exact AddSubgroup.subset_closure ⟨g,π y,rfl⟩
  intro x
  obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective N x
  exact hl (h y)

lemma fixed_growth [Finite A] [Nontrivial A] (hG : IsPGroup p G)
    (n : ℕ) (hA : Nat.card A = p^n) : 1 < Nat.card (fixed G A) := by
  have hn : n ≠ 0 := by
    intro hz
    rw [hz,pow_zero] at hA
    exact Finite.one_lt_card.ne' hA
  have h₀ : (0 : A) ∈ fixedPoints G A := fun t => smul_zero t
  obtain ⟨x,hx,hne⟩ := hG.exists_fixed_point_of_prime_dvd_card_of_fixed_point A
    (by rw [hA]; exact dvd_pow_self p hn) h₀
  letI : Nontrivial (fixed G A) :=
    ⟨⟨0,⟨x,hx⟩,fun e => hne (congrArg Subtype.val e)⟩⟩
  exact Finite.one_lt_card

theorem coinvariant_zero [Finite A] (hG : IsPGroup p G)
    (n : ℕ) (hA : Nat.card A = p^n) (h : ∀ x, x ∈ aug G A) : Subsingleton A := by
  induction n using Nat.strong_induction_on generalizing A with
  | h n ih =>
    rcases subsingleton_or_nontrivial A with h0|ht
    · exact h0
    let N := fixed G A
    have he : 1 < Nat.card N := fixed_growth hG n hA
    have hs : ∀ (g : G) x, x ∈ N → g • x ∈ N := by
      intro g x hx
      rw [show g • x = x from hx g]
      exact hx
    letI := Layer.onQuotient N hs
    obtain ⟨m,hm,hq⟩ := (Nat.dvd_prime_pow hp.out).mp
      (show Nat.card (A ⧸ N) ∣ p^n from hA ▸ N.card_quotient_dvd_card)
    have hmn : m < n := lt_of_le_of_ne hm (by
      intro e
      have hmul : Nat.card N * Nat.card (A ⧸ N) = Nat.card A := N.card_mul_index
      rw [hq,e,hA] at hmul
      have hN := Nat.eq_of_mul_eq_mul_right (show 0 < p^n from pow_pos hp.out.pos n)
        (show Nat.card N * p^n = 1 * p^n by simpa only [one_mul] using hmul)
      omega)
    have hut : Subsingleton (A ⧸ N) := ih m hmn hq (pass_down N hs h)
    have hf (x : A) : x ∈ N := (QuotientAddGroup.eq_zero_iff x).mp (hut.elim _ _)
    have hz : aug G A ≤ ⊥ := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨g,y,rfl⟩
      exact AddSubgroup.mem_bot.mpr (sub_eq_zero.mpr (hf y g))
    exact ⟨fun x y => (AddSubgroup.mem_bot.mp (hz (h x))).trans
      (AddSubgroup.mem_bot.mp (hz (h y))).symm⟩

end Gross.Minimum
