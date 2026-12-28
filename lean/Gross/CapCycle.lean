import Gross.CapOperator

/-! A complete cyclic orbit sum on a module of short nilpotence length. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {C : Type} [AddCommGroup C] {b p : ℕ}

theorem cycle (hp : p.Prime) (hb : b+1 < p) (T : AddMonoid.End C)
    (ht : (T-1)^(b+1) = 0) (c : C) (k : ℕ) (hc : (T^(p^k)) c = c) :
    series T (p^k) c = p^k • c := by
  have hz : p^k • ((T-1) c) = 0 := by
    apply (sum_kernel hp hb ht k _).mp
    rw [←on_mul,show series T (p^k) * (T-1) = T^(p^k)-1 from geom_sum_mul _ _,
        AddMonoidHom.sub_apply,AddMonoid.End.one_apply,hc,sub_self]
  obtain ⟨v,cv,hv⟩ := series_factor hp hb ht k
  rw [hv,cv.eq,on_smul,AddMonoidHom.add_apply,on_mul,AddMonoid.End.one_apply,
      smul_add,←map_nsmul,hz,map_zero,add_zero]

def total (ls : List (AddMonoid.End C × ℕ)) : ℕ :=
  ls.foldr (fun z n => z.2 + n) 0

def orbits (p : ℕ) (ls : List (AddMonoid.End C × ℕ)) : AddMonoid.End C :=
  ls.foldr (fun z T => series z.1 (p^z.2) * T) 1

lemma total_cons (r : ℕ) (T : AddMonoid.End C) (ls : List (AddMonoid.End C × ℕ)) :
    total ((T,r)::ls) = r + total ls := rfl

lemma orbits_cons (p r : ℕ) (T : AddMonoid.End C) (ls : List (AddMonoid.End C × ℕ)) :
    orbits p ((T,r)::ls) = series T (p^r) * orbits p ls := rfl

theorem orbit_product (hp : p.Prime) (hb : b+1 < p)
    (c : C) (ls : List (AddMonoid.End C × ℕ))
    (terms : ∀ z ∈ ls, (z.1-1)^(b+1) = 0 ∧ (z.1^(p^z.2)) c = c) :
    orbits p ls c = p^(total ls) • c := by
  induction ls with
  | nil => simp [total,orbits]
  | cons z ls ih =>
    rcases z with ⟨T,r⟩
    obtain ⟨ht,hc⟩ := terms (T,r) List.mem_cons_self
    have ha := ih (fun v hv => terms v (List.mem_cons_of_mem _ hv))
    rw [orbits_cons,on_mul,ha,map_nsmul,cycle hp hb T ht c r hc,
      smul_smul,Nat.mul_comm,total_cons,pow_add]

variable {G : Type} [Group G]

/-- The transfer at a coset of order p^k, using a factor decomposition
of the quotient by this coset. -/
theorem power_transfer (hp : p.Prime) (hb : b+1 < p)
    (c : C) (ls : List (AddMonoid.End C × ℕ))
    (terms : ∀ z ∈ ls, (z.1-1)^(b+1) = 0 ∧ (z.1^(p^z.2)) c = c)
    (i : C → G) (hi : ∀ (n : ℕ) (x : C), i (n • x) = (i x)^n)
    (g : G) (k m : ℕ) (hk : i c = g^(p^k)) (hm : k + total ls = m) :
    i (orbits p ls c) = g^(p^m) := by
  rw [orbit_product hp hb c ls terms,hi,hk,←pow_mul,←pow_add,hm]

end Gross.Capitulation
