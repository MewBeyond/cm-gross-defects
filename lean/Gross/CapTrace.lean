import Gross.CapOperator

/-! The exact transfer formula and the first level of full capitulation. -/

noncomputable section
namespace Gross.Capitulation

open scoped Classical
open Finset
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {R : Type} [Ring R] {p b : ℕ}

/-- Ordered product of the sums of powers in a finite list of directions. -/
def trace (p r m : ℕ) (us : List R) : R :=
  us.foldr (fun u z => series (u^(p^r)) (p^m) * z) 1

lemma trace_cons (p r m : ℕ) (u : R) (us : List R) :
    trace p r m (u::us) = series (u^(p^r)) (p^m) * trace p r m us := rfl

theorem trace_congruence (hp : p.Prime) (hb : b+1 < p)
    (us : List R) (h : ∀ u ∈ us, (u-1)^(b+1) = 0) (r m : ℕ) :
    ∃ a : R, trace p r m us = p^(us.length*m) • (1:R) + p^(r+m) • a := by
  induction us with
  | nil => exact ⟨0,by simp [trace]⟩
  | cons u us ih =>
    obtain ⟨w,hw⟩ := series_congruence hp hb (h u List.mem_cons_self) r m
    obtain ⟨a,ha⟩ := ih (fun v hv => h v (List.mem_cons_of_mem u hv))
    refine ⟨p^m • a + w * trace p r m us,?_⟩
    rw [trace_cons,hw,add_mul,smul_mul_assoc,one_mul,smul_mul_assoc,smul_add,←add_assoc,
        List.length_cons,Nat.succ_mul,Nat.add_comm (us.length*m),pow_add p m]
    congr 1
    rw [ha,smul_add,smul_smul,smul_smul,smul_smul,Nat.mul_comm (p^(r+m))]

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

/-- Transfer once norms are reduction and lift after norm is the trace. -/
theorem transfer (hp : p.Prime) (hb : b+1 < p)
    (us : List (AddMonoid.End A)) (h : ∀ u ∈ us, (u-1)^(b+1) = 0)
    (r m : ℕ) (small : A →+ B) (large : A →+ C) (lift : B →+ C) (norm : C →+ B)
    (hn : ∀ a, norm (large a) = small a)
    (ht : ∀ c, lift (norm (large c)) = large ((trace p r m us) c))
    (he : ∀ c, p^(r+m) • large c = 0) (a : A) :
    lift (small a) = p^(us.length*m) • large a := by
  obtain ⟨v,hv⟩ := trace_congruence hp hb us h r m
  rw [← hn a,ht,hv,AddMonoidHom.add_apply,on_smul,on_smul,AddMonoid.End.one_apply,
      map_add,map_nsmul,map_nsmul,he,add_zero]

theorem capitulation (hp : p.Prime) (hb : b+1 < p)
    (us : List (AddMonoid.End A)) (h : ∀ u ∈ us, (u-1)^(b+1) = 0)
    (r m : ℕ) (small : A →+ B) (large : A →+ C) (lift : B →+ C) (norm : C →+ B)
    (ho : Function.Surjective small)
    (hn : ∀ a, norm (large a) = small a)
    (ht : ∀ c, lift (norm (large c)) = large ((trace p r m us) c))
    (he : ∀ c, p^(r+m) • large c = 0)
    (hw : ∃ a, ∀ n < r+m, p^n • large a ≠ 0) :
    lift = 0 ↔ r+m ≤ us.length*m := by
  have hh := transfer hp hb us h r m small large lift norm hn ht he
  constructor
  · intro hz
    by_contra! he'
    obtain ⟨a,ha⟩ := hw
    apply ha _ he'
    rw [← hh,hz]
    rfl
  intro ht'
  obtain ⟨n,hn'⟩ := Nat.exists_eq_add_of_le ht'
  apply AddMonoidHom.ext
  intro x
  obtain ⟨a,rfl⟩ := ho x
  rw [hh,hn',pow_add,mul_nsmul,he,smul_zero]
  rfl

/-- In rank three the transition first vanishes at the ceiling of 3r/2. -/
theorem three_levels (hp : p.Prime) (hb : b+1 < p)
    (u v w : AddMonoid.End A) (hu : (u-1)^(b+1) = 0) (hv : (v-1)^(b+1) = 0)
    (hw : (w-1)^(b+1) = 0) (r s : ℕ) (hrs : r ≤ s)
    (small : A →+ B) (large : A →+ C) (lift : B →+ C) (norm : C →+ B)
    (ho : Function.Surjective small)
    (hn : ∀ a, norm (large a) = small a)
    (ht : ∀ c, lift (norm (large c)) = large ((trace p r (s-r) [u,v,w]) c))
    (he : ∀ c, p^s • large c = 0) (hx : ∃ a, ∀ n < s, p^n • large a ≠ 0) :
    (∀ a, lift (small a) = p^(3*(s-r)) • large a) ∧ (lift = 0 ↔ 3*r ≤ 2*s) := by
  have h : ∀ a ∈ [u,v,w], (a-1)^(b+1) = 0 := by
    intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> assumption
  rw [← Nat.add_sub_of_le hrs] at he hx
  refine ⟨transfer hp hb [u,v,w] h r (s-r) small large lift norm hn ht he,?_⟩
  rw [capitulation hp hb [u,v,w] h r (s-r) small large lift norm ho hn ht he hx]
  change (r+(s-r) ≤ 3*(s-r)) ↔ _
  omega

end Gross.Capitulation
