import Gross.LayerDual
import Gross.LayerArithmetic

/-! Transfer to the quotient of a character kernel by its local
subgroups. In the second field the classes at full order are counted
as orbits for the action of the units. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin

abbrev Full {N : ℕ} (M : M4 (ZMod N)) :=
  {S : Set (Point (ZMod N)) // ∃ x, Primitive x ∧ Nat.card (Coin M x) = N ∧ S = orbit x}

theorem coincidence {N : ℕ} [NeZero N] (M : M4 (ZMod N))
    (h : ∀ x, Primitive x → IsAddCyclic (CoinDual M x)) :
    Nat.card (Full M) = Nat.card (Winners M) := by
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro S
  refine exists_congr fun x => and_congr_right fun hx => ?_
  rw [(primal M x (h x hx)).2,Nat.card_eq_fintype_card (α := ZMod N),ZMod.card]

theorem vanishing :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
      ∀ (n : ℕ) (x : Point (Coeff n)), Primitive x →
        Subsingleton (Coin (reduction M n) x) := by
  obtain ⟨M,hm,h⟩ := first
  exact ⟨M,hm,fun n x hx => primal_zero _ _ (h n x hx)⟩

theorem enumerated :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
      ∀ (n : ℕ), (∀ x : Point (Coeff n), Primitive x →
        IsAddCyclic (Coin (reduction M n) x) ∧
        Nat.card (Coin (reduction M n) x) ≤ 101^(n+1)) ∧
        Nat.card (Full (reduction M n)) = 196*101^n := by
  obtain ⟨M,hm,h⟩ := second
  refine ⟨M,hm,fun n => ⟨fun x hx => ?_,?_⟩⟩
  · obtain ⟨hc,ho⟩ := (h n).1 x hx
    obtain ⟨hj,he⟩ := primal _ _ hc
    exact ⟨hj,he.trans_le ho⟩
  · exact (coincidence _ (fun x hx => ((h n).1 x hx).1)).trans (h n).2

end Gross.Layer
