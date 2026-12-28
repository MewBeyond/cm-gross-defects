import Gross.DescentCommutator

/-! Compare the two images inside the abelianization, including the local kernels. -/

noncomputable section
namespace Gross.Descent

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

open Function Module Frame Layer
open scoped Twin

variable {G A V W : Type} [Group G] [AddCommGroup A] [AddCommGroup V] [AddCommGroup W]
    [DistribMulAction G A]

lemma equal_images (j : A →+ W) (f : V →+ W) (N : AddSubgroup A) (D : AddSubgroup V)
    (hj : j.ker = N) (hf : f.ker = D) (he : j.range = f.range) :
    Nonempty ((A ⧸ N) ≃+ (V ⧸ D)) := by
  subst N D
  have h : Nonempty (↥j.range ≃+ ↥f.range) := by rw [he]; exact ⟨AddEquiv.refl _⟩
  obtain ⟨e⟩ := h
  exact ⟨(QuotientAddGroup.quotientKerEquivRange j).trans
      (e.trans (QuotientAddGroup.quotientKerEquivRange f).symm)⟩

variable {R : Type} [CommRing R] (M : M4 R) (x : Point R)

/-- In the abelianization W of the group P over the ground field, the
subgroup over the chosen cyclic layer is the image of the character kernel.
The local inertia and decomposition conditions are the kernel of u. -/
def Realizes (M : M4 R) (x : Point R) (g : G) (A : Type) [AddCommGroup A] [DistribMulAction G A] : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (j : A →+ W) (u : Dual R (Point R) →+ W),
    FromCyclic g j ∧ u.ker = (sums M x).toAddSubgroup ∧
      ∀ w, (∃ a, j a = w) ↔ ∃ v : globalKernel x, u v.val = w

theorem identify (g : G) (h : Realizes M x g A) :
    Nonempty (classesOf A g ≃+ Coin M x) := by
  obtain ⟨W,hW,j,u,hj,hu,hr⟩ := h
  letI := hW
  let f : (↥(globalKernel x)) →+ W :=
    u.comp (globalKernel x).subtype.toAddMonoidHom
  let N : AddSubgroup (↥(globalKernel x)) := (norms M x).toAddSubgroup
  have hd : f.ker = N := by
    ext a
    change (a.val ∈ u.ker) ↔ a.val ∈ (sums M x).toAddSubgroup
    rw [hu]
  exact equal_images (V := ↥(globalKernel x)) j f (displacement A g).range
      N (derived g j hj) hd (by ext w; exact hr w)

end Gross.Descent
