import Gross.Blend
import Gross.Trade

/-! Only linear equations over the base field have to be solved. -/

noncomputable section
namespace Gross.Bilateral

open Matrix MvPolynomial Blend
open scoped Classical
set_option autoImplicit false

variable {S Z F I T A B : Type} [Field F] [Fintype S] [Fintype Z] [Fintype I] [Fintype T]
    (l : Layout S Z I T A B F) (s : ∀ D, Tangent l D) (O : Type)

namespace Layout

def slopes (i : S) : Pol S Z O F := combine O fun a => (s (single a)).d i

def correction : Step (l.b.map C) (indeterminates S Z O F - diagonal Z (slopes l s O)) where
  H := mix O (fun a => (s (single a)).w.H)
  J := mix O (fun a => (s (single a)).w.J)
  nh := by
    change l.b.N.map C * _ = -(_ * l.b.U.map C)
    unfold slopes
    rw [← mul_left,← matrix_units O (fun a => (s (single a)).d),← mul_right,← Blend.neg]
    exact congrArg (mix O) (funext fun a => (s (single a)).w.nh)
  jn := by
    change _ * l.b.N.map C = -(l.b.V.map C * _)
    unfold slopes
    rw [← mul_right,← matrix_units O (fun a => (s (single a)).d),← mul_left,← Blend.neg]
    exact congrArg (mix O) (funext fun a => (s (single a)).w.jn)
  lh := by
    change l.b.L.map (C : F →+* Pol S Z O F) * mix O (fun a => (s (single a)).w.H) = 0
    rw [← mul_left]
    exact (congrArg (mix O) (funext fun a => (s (single a)).w.lh)).trans (Blend.zero O)
  jg := by
    change mix O (fun a => (s (single a)).w.J) * l.b.G.map (C : F →+* Pol S Z O F) = 0
    rw [← mul_right]
    exact (congrArg (mix O) (funext fun a => (s (single a)).w.jg)).trans (Blend.zero O)

lemma mark_base (i : S) : mark (l.b.map (C : F →+* Pol S Z O F)).U i = 1 := by
  change (∑ j, C (l.b.U (.inl i) j)) = 1
  rw [← map_sum]
  exact (congrArg C (l.initial i)).trans (map_one C)

def plan : Plan S Z O I T A B F where
  center := l.b.N
  b := l.b.map C
  same := rfl
  d := slopes l s O
  w := correction l s O
  hd _ := in_origin _ _
  hh _ _ := in_origin _ _
  hj _ _ := in_origin _ _
  hr z i := by
    change C (l.b.U (.inr z) i) + combine O (fun a => (s (single a)).w.H (.inr z) i) = 0
    rw [l.hr,map_zero,zero_add]
    exact Blend.vanishes _ (fun a => (s (single a)).hr z i)
  hl z i := by
    change C (l.b.V i (.inr z)) + combine O (fun a => (s (single a)).w.J i (.inr z)) = 0
    rw [l.hl,map_zero,zero_add]
    exact Blend.vanishes _ (fun a => (s (single a)).hl z i)
  initial := mark_base l O
  fixedD := l.dpos
  fixedV := l.vpos
  sd i := Blend.vanishes O (fun a => (s (single a)).sd i)
  sv i := by
    simp only [mark,Step.right,Matrix.add_apply,Finset.sum_add_distrib]
    rw [show (∑ j, (l.b.map (C : F →+* Pol S Z O F)).U (.inl (l.vpos i)) j) = 1 from
      mark_base l O _,add_eq_left]
    let f := fun a j => (s (single a)).w.H (.inl (l.vpos i)) j
    exact (Blend.sum O f).symm.trans (Blend.vanishes _ (fun a => (s (single a)).sv i))

end Layout
end Gross.Bilateral
