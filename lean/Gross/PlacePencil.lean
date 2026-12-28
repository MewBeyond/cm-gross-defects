import Gross.Closure

/-! Finite exceptional sets in pencils of injections over any field. -/

noncomputable section
namespace Gross.Places

open scoped Classical
open Module Submodule Function
set_option autoImplicit false
set_option maxHeartbeats 700000

variable {K A B : Type} [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]

lemma independent {ι : Type} (v : ι → A) (a : ι → K) (f : A →ₗ[K] A)
    (h : ∀ i, f (v i) = a i • v i) (e : Injective a) (hn : ∀ i, v i ≠ 0) :
    LinearIndependent K v := by
  rw [linearIndependent_iff']
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j t hj ih =>
    intro g hg
    rw [Finset.sum_insert hj] at hg
    let L : A →ₗ[K] A := f - a j • LinearMap.id
    have he (i : ι) : L (g i • v i) = (g i * (a i-a j)) • v i := by
      rw [map_smul]
      change g i • (f (v i) - a j • v i) = _
      rw [h,← sub_smul,smul_smul]
    have hh := congrArg L hg
    rw [map_add,map_sum,he,sub_self,mul_zero,zero_smul,zero_add,map_zero] at hh
    simp only [he] at hh
    have ht := ih (fun i => g i * (a i-a j)) hh
    have hz (i) (hi : i ∈ t) : g i = 0 :=
      (mul_eq_zero.mp (ht i hi)).resolve_right (sub_ne_zero.mpr
        (fun q => hj (e q ▸ hi)))
    have hs : ∑ i ∈ t, g i • v i = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [hz i hi,zero_smul]
    rw [hs,add_zero] at hg
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact (smul_eq_zero.mp hg).resolve_right (hn i)
    · exact hz i hi

theorem pencil [FiniteDimensional K A] (u w : A →ₗ[K] B) (h : Injective w) :
    {t : K | ¬ Injective (u+t • w)}.Finite := by
  let S := {t : K | ¬ Injective (u+t • w)}
  obtain ⟨q,hq⟩ := w.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h)
  let f := -(q.comp u)
  have pick (t : S) : ∃ x : A, x ≠ 0 ∧ f x = t.val • x := by
    by_contra! ht
    apply t.property
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    by_contra he
    apply ht x he
    have wx : q (w x) = x := DFunLike.congr_fun hq x
    change -(q (u x)) = t.val • x
    change u x + t.val • w x = 0 at hx
    have z := congrArg q hx
    rw [map_add,map_smul,wx,map_zero] at z
    exact neg_eq_of_add_eq_zero_right z
  choose v hv he using pick
  have li := independent v Subtype.val f he Subtype.val_injective hv
  exact Set.finite_coe_iff.mp li.finite

variable {U : Type} [AddCommGroup U] [Module K U] [FiniteDimensional K A]

lemma tested (u w : A →ₗ[K] B) (r : A →ₗ[K] U)
    (h : ∀ x, w x = 0 → r x = 0 → x = 0) :
    {t : K | ∃ x : A, (u+t • w) x = 0 ∧ r x = 0 ∧ x ≠ 0}.Finite := by
  have hw : Injective (w.prod r) := by
    apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    exact h x (congrArg Prod.fst hx) (congrArg Prod.snd hx)
  apply (pencil (u.prod 0) (w.prod r) hw).subset
  rintro t ⟨x,hx,hr,hne⟩ hi
  apply hne
  apply hi
  rw [map_zero]
  exact Prod.ext hx (show (0:U) + t • r x = 0 by rw [hr,smul_zero,zero_add])

end Gross.Places
