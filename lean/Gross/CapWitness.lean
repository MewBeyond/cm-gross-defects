import Gross.CapTrace
import Mathlib.Data.ZMod.Basic

/-! Sharpness from a single quotient map. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000



variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- A cyclic quotient of full order witnesses sharpness even if there are
additional short cyclic summands. -/
lemma witness {p s : ℕ} (hp : p.Prime) (q : A →+ C)
    (hk : ∀ a, q a = 0 ↔ ∃ c, p^s • c = a)
    (f : A →+ ZMod (p^s)) (hf : ∃ a, f a = 1) :
    ∃ a, ∀ n < s, p^n • q a ≠ 0 := by
  obtain ⟨a,ha⟩ := hf
  refine ⟨a,?_⟩
  intro n hn e
  rw [← map_nsmul,hk] at e
  obtain ⟨c,hc⟩ := e
  have hz : (↑(p^n) : ZMod (p^s)) = 0 := by
    have h := congrArg f hc
    rw [map_nsmul,map_nsmul,ha,nsmul_eq_mul,nsmul_eq_mul,
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_refl _),zero_mul,mul_one] at h
    exact h.symm
  exact hn.not_ge ((Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp
    ((ZMod.natCast_eq_zero_iff _ _).mp hz))

theorem transition {p b : ℕ} (hp : p.Prime) (hb : b+1 < p)
    (u v w : AddMonoid.End A) (hu : (u-1)^(b+1) = 0) (hv : (v-1)^(b+1) = 0)
    (hw : (w-1)^(b+1) = 0) (r s : ℕ) (hrs : r ≤ s)
    (small : A →+ B) (large : A →+ C) (lift : B →+ C) (norm : C →+ B)
    (ho : Function.Surjective small)
    (hn : ∀ a, norm (large a) = small a)
    (ht : ∀ c, lift (norm (large c)) = large ((trace p r (s-r) [u,v,w]) c))
    (hk : ∀ a, large a = 0 ↔ ∃ c, p^s • c = a)
    (f : A →+ ZMod (p^s)) (hf : ∃ a, f a = 1) :
    (∀ a, lift (small a) = p^(3*(s-r)) • large a) ∧ (lift = 0 ↔ 3*r ≤ 2*s) := by
  refine three_levels hp hb u v w hu hv hw r s hrs small large lift norm ho hn ht ?_
    (witness hp large hk f hf)
  intro c
  exact (map_nsmul large _ _).symm.trans ((hk _).mpr ⟨c,rfl⟩)

end Gross.Capitulation
