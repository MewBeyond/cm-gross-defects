import Gross.Omissions
import Gross.Assignments

/-! Equality at the joint lower bound forces equality for both marginal costs. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Finset

variable {S K F : Type} [Fintype S] [Field K] [Field F] [Algebra F K]
  {a b : S → K} {p : S} {α β γ : ℕ}

namespace Links

variable (d : Links p)

theorem upper (h : d.constrained F a b) (hp : b p = 1)
    (ha : #d.A+α = Fintype.card S) (hb : β+1+#d.B = Fintype.card S+#d.H+#d.C)
    (hg : γ+#d.H = α+β) :
    Fits F (Sum.elim a b) γ ∧ (Costs F (Sum.elim a b) γ →
      ExactCost F a α ∧ ExactCost F b β ∧ ExactCost F (Sum.elim a b) γ) := by
  have h1 : Fits F a α := by
    apply fits_free (fun i : d.A => i.val) Subtype.val_injective (fun i => h.1 i i.2)
    rw [Fintype.card_coe]
    omega
  have h2 : #d.C ≤ #d.B := card_le_card d.sub'
  have h3 := d.cut_size
  have h4 := card_le_card d.sub_cut
  have h5 := card_le_univ d.paired
  rw [d.paired_size] at h5
  have h6 : β+#d.fixed = Fintype.card S := by
    rw [fixed,card_sdiff_of_subset d.sub_cut]
    omega
  have h7 := d.direction h hp h6
  have h8 : β-#d.H+#d.cut = Fintype.card S := by
    have := card_le_univ d.cut
    omega
  have h9 : α-#d.H+#d.paired = Fintype.card S := by rw [d.paired_size]; omega
  have h10 : Fits F (Sum.elim a b) γ := by
    rw [show γ = α+(β-#d.H) by omega]
    exact d.forward h hp h1 h8
  refine ⟨h10,fun hc => ⟨⟨?_,h1⟩,⟨?_,h7⟩,hc,h10⟩⟩
  · intro I inst g he
    have := (d.forward h hp (show Fits F a (Fintype.card I) from
      ⟨I,inst,g,le_rfl,he⟩) h8).bound hc
    omega
  · intro I inst g he
    have := (d.backward h (show Fits F b (Fintype.card I) from
      ⟨I,inst,g,le_rfl,he⟩) h9).bound hc
    omega

end Links

end Gross.Spectrum
