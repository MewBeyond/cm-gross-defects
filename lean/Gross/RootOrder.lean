import Gross.RootBlocks

/-! Successive root degrees for a prescribed number of newly fixed labels. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

variable {β : Type} [Fintype β] [DecidableEq β]

lemma movable (hc : 3 ≤ card β) (x : β) : ∃ g : alternatingGroup β, g.val x ≠ x := by
  obtain ⟨b,c,hb,hd,hbc⟩ := apart {x} (by rw [Finset.card_singleton];omega)
  have hb' : b ≠ x := fun e => hb (Finset.mem_singleton.mpr e)
  have hd' : c ≠ x := fun e => hd (Finset.mem_singleton.mpr e)
  refine ⟨⟨swap x b * swap x c,
    (isThreeCycle_swap_mul_swap_same hb'.symm hd'.symm hbc).mem_alternatingGroup⟩,?_⟩
  change (swap x b * swap x c) x ≠ x
  rw [mul_apply,swap_apply_left,swap_apply_of_ne_of_ne hd' hbc.symm]
  exact hd'

omit [Fintype α] [DecidableEq α] in
lemma unfixed (hc : 3 ≤ card β) {H : Subgroup (Perm α)}
    {e : Letters α β} (hr : Retains H e) (x : β) : ¬ Fixed H (e.lab x) := by
  intro h
  obtain ⟨g,hg⟩ := movable hc x
  have he := h _ (hr g)
  rw [e.agrees] at he
  exact hg (e.lab.injective he)

omit [DecidableEq α] in
theorem schedule_aux {H F : Subgroup (Perm α)} {ds : List ℕ}
    (chain : Chain H ds F) {n m : ℕ} (hc : 39 + m ≤ n) (ha : n ≤ 42)
    (h : Targets H F n m) : Schedule n m ds := by
  induction chain generalizing n m with
  | last H =>
    by_cases hz : m = 0
    · exact hz ▸ Schedule.zero _ _
    obtain ⟨T,inst,dec,e,s,rfl,hm,hr,hf⟩ := h
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    exact (unfixed (by omega) hr x (hf x hx)).elim
  | @next H J F d ds step _ ih =>
    by_cases hz : m = 0
    · exact hz ▸ Schedule.zero _ _
    obtain ⟨T,inst,dec,e,s,rfl,hs,hr,hf⟩ := h
    by_cases ht : test J e = ⊤
    · exact Schedule.skip (ih hc ha ⟨T,inst,dec,e,s,rfl,hs,full ht,hf⟩)
    have hi := index_step step (by omega) hr ht
    by_cases hd : (card T).choose m ≤ d
    · apply Schedule.take (Nat.pos_of_ne_zero hz) le_rfl hd
      rw [Nat.sub_self]
      exact Schedule.zero _ _
    obtain ⟨b,hb,hm,hc',h'⟩ := bounded_loss (by omega) ha (by omega) ht
      (hi.trans_lt (lt_of_not_ge hd)) hs hf
    exact Schedule.take hb hm.le (hc'.trans hi) (ih (by omega) (by omega) h')

/-- A necessary sequence of payments by binomial coefficients for
arbitrary individual degrees. -/
theorem block_costs {H F : Subgroup (Perm α)} {ds : List ℕ} (chain : Chain H ds F)
    (h : alternatingGroup α ≤ H) {m : ℕ} (hc : 39 + m ≤ card α) (ha : card α ≤ 42)
    (s : Finset α) (hm : m ≤ s.card) (hf : ∀ x ∈ s, Fixed F x) :
    Schedule (card α) m ds := by
  let e : Letters α α := ⟨MonoidHom.id _,Function.Embedding.refl _,fun _ _ => rfl⟩
  exact schedule_aux chain hc ha
    ⟨α,inferInstance,inferInstance,e,s,rfl,hm,fun g => h g.property,hf⟩

lemma under_cap {n m : ℕ} {ds : List ℕ} (h : Schedule n m ds)
    (hc : 39 + m ≤ n) (ha : n ≤ 42) (cap : ∀ d ∈ ds, d ≤ 42) :
    Ordered n m ds := by
  induction h with
  | zero => exact Ordered.zero _ _
  | skip _ ih => exact Ordered.skip (ih hc ha (fun d hd => cap d (List.mem_cons_of_mem _ hd)))
  | @take n m b d ds hb hm hd hs ih =>
    have ht := cap d List.mem_cons_self
    have he : b = 1 := by
      by_contra h
      have hi : 780 ≤ n.choose b :=
        ((by decide : 780 ≤ Nat.choose 40 2).trans (Nat.choose_le_choose 2 (by omega))).trans
          (choose_inc (by omega) (by omega) (by omega))
      omega
    subst b
    rw [Nat.choose_one_right] at hd
    cases m with
    | zero => omega
    | succ m => exact Ordered.take hd (ih (by omega) (by omega)
        (fun k hk => cap k (List.mem_cons_of_mem _ hk)))

theorem ordered_costs {H F : Subgroup (Perm α)} {ds : List ℕ}
    (chain : Chain H ds F) (cap : ∀ d ∈ ds, d ≤ 42)
    (h : alternatingGroup α ≤ H) {m : ℕ} (hc : 39 + m ≤ card α) (ha : card α ≤ 42)
    (s : Finset α) (hm : m ≤ s.card) (hf : ∀ x ∈ s, Fixed F x) :
    Ordered (card α) m ds :=
  under_cap (block_costs chain h hc ha s hm hf) hc ha cap

end Gross.Permutation
