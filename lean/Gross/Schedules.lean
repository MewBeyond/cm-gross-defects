import Gross.RootOrder

/-! Explicit minimal lists for selecting one, two or three labels. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

/-- An ordered subsequence dominating the required list entry by entry. -/
def Pays (requirements : List ℕ) : List ℕ → Prop :=
  requirements.foldr (fun a f ds =>
    ∃ x d y, ds = x ++ d::y ∧ a ≤ d ∧ f y) (fun _ => True)

lemma pays_nil (ds : List ℕ) : Pays [] ds := trivial

lemma pays_cons (a : ℕ) (rest ds : List ℕ) :
    Pays (a::rest) ds ↔ ∃ x d y, ds = x ++ d::y ∧ a ≤ d ∧ Pays rest y := Iff.rfl

lemma later {n m : ℕ} (x : List ℕ) {ds : List ℕ} (h : Schedule n m ds) :
    Schedule n m (x ++ ds) := by
  induction x with
  | nil => exact h
  | cons _ _ ih => exact .skip ih

lemma first_block {n m : ℕ} {ds : List ℕ} (h : Schedule n m ds) (hm : 0 < m) :
    ∃ b x d y, ds = x ++ d::y ∧ 0 < b ∧ b ≤ m ∧ n.choose b ≤ d ∧
      Schedule (n-b) (m-b) y := by
  induction h with
  | zero => omega
  | @skip n m d ds h ih =>
    obtain ⟨b,x,a,y,e,hb,he,hc,hr⟩ := ih hm
    exact ⟨b,d::x,a,y,by rw [e];rfl,hb,he,hc,hr⟩
  | @take n m b d ds hb he hc hr =>
    exact ⟨b,[],d,ds,rfl,hb,he,hc,hr⟩

lemma pays_one (n : ℕ) (ds : List ℕ) : Schedule n 1 ds ↔ Pays [n] ds := by
  constructor
  · intro h
    obtain ⟨b,x,d,y,e,hb,he,hc,_⟩ := first_block h (by decide)
    rw [show b = 1 by omega,Nat.choose_one_right] at hc
    exact ⟨x,d,y,e,hc,trivial⟩
  rintro ⟨x,d,y,rfl,h,_⟩
  exact later x (.take (by decide : 0 < 1) le_rfl (by rwa [Nat.choose_one_right]) (.zero _ _))

lemma pays_two (n : ℕ) (ds : List ℕ) :
    Schedule n 2 ds ↔ Pays [n.choose 2] ds ∨ Pays [n,n-1] ds := by
  constructor
  · intro h
    obtain ⟨b,x,d,y,e,hb,he,hc,hr⟩ := first_block h (by decide)
    rcases (show b=1 ∨ b=2 by omega) with rfl|rfl
    · rw [Nat.choose_one_right] at hc
      exact Or.inr ⟨x,d,y,e,hc,(pays_one _ _).mp hr⟩
    exact Or.inl ⟨x,d,y,e,hc,trivial⟩
  rintro (⟨x,d,y,rfl,h,_⟩|⟨x,d,y,rfl,h,hr⟩)
  · exact later x (.take (by decide : 0 < 2) le_rfl h (.zero _ _))
  exact later x (.take (by decide : 0 < 1) (by decide) (by rwa [Nat.choose_one_right])
    ((pays_one _ _).mpr hr))

theorem pays_three (n : ℕ) (ds : List ℕ) :
    Schedule n 3 ds ↔ Pays [n.choose 3] ds ∨ Pays [n.choose 2,n-2] ds ∨
      Pays [n,(n-1).choose 2] ds ∨ Pays [n,n-1,n-2] ds := by
  constructor
  · intro h
    obtain ⟨b,x,d,y,e,hb,he,hc,hr⟩ := first_block h (by decide)
    rcases (show b=1 ∨ b=2 ∨ b=3 by omega) with rfl|rfl|rfl
    · rw [Nat.choose_one_right] at hc
      rcases (pays_two _ _).mp hr with h1|h2
      · exact Or.inr (Or.inr (Or.inl ⟨x,d,y,e,hc,h1⟩))
      rw [Nat.sub_sub] at h2
      exact Or.inr (Or.inr (Or.inr ⟨x,d,y,e,hc,h2⟩))
    · exact Or.inr (Or.inl ⟨x,d,y,e,hc,(pays_one _ _).mp hr⟩)
    exact Or.inl ⟨x,d,y,e,hc,trivial⟩
  rintro (⟨x,d,y,rfl,h,_⟩|⟨x,d,y,rfl,h,hr⟩|⟨x,d,y,rfl,h,hr⟩|⟨x,d,y,rfl,h,hr⟩)
  · exact later x (.take (by decide : 0 < 3) le_rfl h (.zero _ _))
  · exact later x (.take (by decide : 0 < 2) (by decide) h ((pays_one _ _).mpr hr))
  · exact later x (.take (by decide : 0 < 1) (by decide) (by rwa [Nat.choose_one_right])
      ((pays_two _ _).mpr (Or.inl hr)))
  exact later x (.take (by decide : 0 < 1) (by decide) (by rwa [Nat.choose_one_right])
    ((pays_two _ _).mpr (Or.inr (by rw [Nat.sub_sub];exact hr))))

theorem three_planes (ds : List ℕ) :
    Schedule 42 3 ds ↔ Pays [11480] ds ∨ Pays [861,40] ds ∨
      Pays [42,820] ds ∨ Pays [42,41,40] ds := by
  rw [pays_three,show Nat.choose 42 3 = 11480 by decide,
      show Nat.choose 42 2 = 861 by decide,show Nat.choose (42-1) 2 = 820 by decide]

theorem two_planes (ds : List ℕ) :
    Schedule 42 2 ds ↔ Pays [861] ds ∨ Pays [42,41] ds := by
  rw [pays_two,show Nat.choose 42 2 = 861 by decide]

end Gross.Permutation
