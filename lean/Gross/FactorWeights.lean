import Gross.FactorIndex

/-! The weights for the alternating groups in the simultaneous lifting problem. -/

noncomputable section
namespace Gross.Factors

open Subgroup
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {G : Type} [Group G]

open Equiv Equiv.Perm Fintype

lemma perm_price {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    {n : ℕ} (hc : 5 ≤ n) (he : 2 * Nat.card S = n.factorial)
    (T : Subgroup S) (h : T ≠ ⊤) : n ≤ T.index := by
  have hcore : T.normalCore = ⊥ :=
    (Subgroup.Normal.eq_bot_or_eq_top (H := T.normalCore) inferInstance).resolve_right
      (fun e => h (top_unique (e ▸ normalCore_le T)))
  have hd : T.normalCore.index ∣ T.index.factorial := by
    rw [normalCore_eq_ker,index_ker,index_eq_card,← Nat.card_perm]
    exact card_subgroup_dvd_card _
  rw [hcore,index_bot] at hd
  have hl := Nat.le_of_dvd (Nat.factorial_pos _) hd
  by_contra! lt
  have hu := hl.trans (Nat.factorial_le (show T.index ≤ n-1 by omega))
  have hb := Nat.mul_lt_mul_of_pos_right (show 2 < n by omega) (Nat.factorial_pos (n-1))
  rw [Nat.mul_factorial_pred (by omega : n ≠ 0)] at hb
  omega

lemma square_factorial {n : ℕ} (hc : 5 ≤ n) :
    2*(n*n) ≤ n.factorial := by
  induction n,hc using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    rw [Nat.factorial_succ,← mul_assoc,mul_comm _ (n+1)]
    apply Nat.mul_le_mul_left
    apply le_trans _ ih
    apply Nat.mul_le_mul_left
    have h := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
    omega

lemma alt_nonabelian {β : Type} [Fintype β] [DecidableEq β]
    (hc : 5 ≤ card β) : ∃ x y : alternatingGroup β, x*y ≠ y*x := by
  obtain ⟨a,b,_,_,ab⟩ := Permutation.apart (∅ : Finset β) (by simp;omega)
  obtain ⟨c,d,ca,da,cd⟩ := Permutation.apart ({a,b} : Finset β) (by
    rw [Finset.card_pair ab];omega)
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at ca da
  let x : alternatingGroup β :=
    ⟨swap a b * swap a c,(isThreeCycle_swap_mul_swap_same ab (Ne.symm ca.1) (Ne.symm ca.2)).mem_alternatingGroup⟩
  let y : alternatingGroup β :=
    ⟨swap a b * swap a d,(isThreeCycle_swap_mul_swap_same ab (Ne.symm da.1) (Ne.symm da.2)).mem_alternatingGroup⟩
  refine ⟨x,y,fun e => cd.symm ?_⟩
  have h := congrArg (fun g : alternatingGroup β => g.val a) e
  change (swap a b * swap a c) ((swap a b * swap a d) a) =
    (swap a b * swap a d) ((swap a b * swap a c) a) at h
  rwa [mul_apply,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne da.1 da.2,
    swap_apply_of_ne_of_ne da.1 cd.symm,swap_apply_of_ne_of_ne da.1 da.2,
    mul_apply,mul_apply,swap_apply_left,swap_apply_of_ne_of_ne ca.1 ca.2,
    swap_apply_of_ne_of_ne ca.1 cd,swap_apply_of_ne_of_ne ca.1 ca.2] at h

theorem alternating_weight {β : Type} [Fintype β] [DecidableEq β]
    (hc : 5 ≤ card β) (hs : IsSimpleGroup (alternatingGroup β))
    {f : alternatingGroup β →* G} (hi : Function.Injective f) :
    Weight f.range (card β) := by
  haveI : Nontrivial β := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  let e := MonoidHom.ofInjective hi
  haveI : IsSimpleGroup f.range := MulEquiv.isSimpleGroup e.symm
  have he := two_mul_nat_card_alternatingGroup (α := β)
  rw [Nat.card_congr e.toEquiv,Nat.card_perm,Nat.card_eq_fintype_card (α := β)] at he
  refine ⟨inferInstance,?_,by omega,?_,perm_price hc he⟩
  · obtain ⟨x,y,h⟩ := alt_nonabelian hc
    refine ⟨f x,⟨x,rfl⟩,f y,⟨y,rfl⟩,fun p => h (hi ?_)⟩
    rwa [map_mul,map_mul]
  have hx := square_factorial hc
  omega

theorem quintic_weight {f : alternatingGroup (Fin 5) →* G} (hi : Function.Injective f) :
    Weight f.range 5 := by
  simpa only [Fintype.card_fin] using
    alternating_weight (β := Fin 5) (by simp) inferInstance hi

theorem large_weight {β : Type} [Fintype β] [DecidableEq β]
    (hc : 8 ≤ card β) {f : alternatingGroup β →* G} (hi : Function.Injective f) :
    Weight f.range (card β) := by
  haveI := alternatingGroup.nontrivial_of_three_le_card (by omega : 3 ≤ card β)
  exact alternating_weight (by omega)
    { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := Permutation.normal_cases hc } hi

end Gross.Factors
