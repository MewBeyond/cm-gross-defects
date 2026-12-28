import Gross.CutBounds

/-! A step is either abelian on the preceding group or has bounded relative index. -/

noncomputable section
namespace Gross.Permutation

open Equiv Equiv.Perm Subgroup Fintype
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

variable {α : Type} [Fintype α] [DecidableEq α]

def Step (H J : Subgroup (Perm α)) (d : ℕ) : Prop :=
  (∀ u ∈ H, ∀ v ∈ H, u*v*u⁻¹*v⁻¹ ∈ J) ∨ J.relIndex H ≤ d

/-- The condition on analytic and radical steps can be recorded with a
zero in the degree list. -/
inductive Chain : Subgroup (Perm α) → List ℕ → Subgroup (Perm α) → Prop where
  | last (H) : Chain H [] H
  | next {H J F d ds} : Step H J d → Chain J ds F → Chain H (d :: ds) F

/-- The degree list has an ordered subsequence of length m which
dominates n, n-1, ..., n-m+1. -/
inductive Ordered : ℕ → ℕ → List ℕ → Prop where
  | zero (n ds) : Ordered n 0 ds
  | skip {n m d ds} : Ordered n m ds → Ordered n m (d :: ds)
  | take {n m d ds} : n ≤ d → Ordered (n-1) m ds → Ordered n (m+1) (d :: ds)

variable {β : Type} [Fintype β] [DecidableEq β]

/-- Action on distinguished letters. On other letters no compatibility
condition is needed. -/
structure Letters (α β : Type) where
  act : Perm β →* Perm α
  lab : β ↪ α
  agrees : ∀ (g : Perm β) (x : β), act g (lab x) = lab (g x)

def Retains (H : Subgroup (Perm α)) (e : Letters α β) : Prop :=
  ∀ g : alternatingGroup β, e.act g.val ∈ H

/-- An ordered sequence of paid blocks. At the time a block of size
b is selected among n remaining labels, the degree must cover n choose b. -/
inductive Schedule : ℕ → ℕ → List ℕ → Prop where
  | zero (n ds) : Schedule n 0 ds
  | skip {n m d ds} : Schedule n m ds → Schedule n m (d :: ds)
  | take {n m b d ds} : 0 < b → b ≤ m → n.choose b ≤ d →
      Schedule (n-b) (m-b) ds → Schedule n m (d :: ds)

def omitSet (e : Letters α β) (p : β → Prop) : Letters α {z // ¬p z} where
  act := e.act.comp (ofSubtype (p := fun z => ¬p z))
  lab := (Function.Embedding.subtype _).trans e.lab
  agrees := by
    intro g z
    change e.act (ofSubtype g) (e.lab z.val) = e.lab (g z).val
    rw [e.agrees,ofSubtype_apply_of_mem (a := z.val) g z.property]

def test (J : Subgroup (Perm α)) (e : Letters α β) :=
  J.comap (e.act.comp (alternatingGroup β).subtype)

omit [Fintype α] [DecidableEq α] in
lemma full {J : Subgroup (Perm α)} {e : Letters α β}
    (h : test J e = ⊤) : Retains J e := by
  intro g
  change g ∈ test J e
  rw [h]
  exact mem_top _

omit [Fintype α] [DecidableEq α] in
lemma reduce_test (J : Subgroup (Perm α)) (e : Letters α β) (p : β → Prop) :
    cut (asPerm (test J e)) p ≤ J.comap (omitSet e p).act := by
  intro g hg
  obtain ⟨u,hu,eu⟩ := mem_map.mp (mem_comap.mp hg)
  change e.act (ofSubtype g) ∈ J
  rw [← eu]
  exact hu

omit [Fintype α] [DecidableEq α] in
lemma full_cut {J : Subgroup (Perm α)} {e : Letters α β} {p : β → Prop}
    (hc : 8 ≤ card {z // ¬p z})
    (hi : (cut (asPerm (test J e)) p).index < card {z // ¬p z}) :
    Retains J (omitSet e p) :=
  fun g => reduce_test J e p (contains_small hc hi g.property)

omit [DecidableEq α] in
lemma index_step {H J : Subgroup (Perm α)} {d : ℕ} (hs : Step H J d)
    (hc : 8 ≤ card β) {e : Letters α β} (hr : Retains H e)
    (ht : test J e ≠ ⊤) : (test J e).index ≤ d := by
  let f := e.act.comp (alternatingGroup β).subtype
  rcases hs with ha|hi
  · apply False.elim
    apply ht
    apply perfect hc
    intro u v
    change f (u*v*u⁻¹*v⁻¹) ∈ J
    rw [map_mul,map_mul,map_mul,map_inv,map_inv]
    exact ha _ (hr u) _ (hr v)
  have hf : f.range ≤ H := by
    rintro _ ⟨u,rfl⟩
    exact hr u
  rw [show test J e = J.comap f from rfl,index_comap]
  exact (relIndex_le_of_le_right hf (show J.relIndex H ≠ 0 from
    index_ne_zero_of_finite (H := J.subgroupOf H))).trans hi

omit [Fintype α] [DecidableEq α] in
lemma index_cut {J : Subgroup (Perm α)} (e : Letters α β) (p : β → Prop) :
    (test J (omitSet e p)).index ≤ (cut (asPerm (test J e)) p).index := by
  have h := reduce_test J e p
  rw [test,← Subgroup.comap_comap]
  have hh := Subgroup.relIndex_le_of_le_left h
    (show (cut (asPerm (test J e)) p).relIndex ⊤ ≠ 0 by
      rw [relIndex_top_right]; exact index_ne_zero_of_finite)
  rw [relIndex_top_right,relIndex_top_right] at hh
  exact (pull_bound _ _).trans hh

end Gross.Permutation
