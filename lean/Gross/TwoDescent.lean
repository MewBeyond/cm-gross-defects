import Mathlib.GroupTheory.Commutator.Basic

/-! Descent through abelianization with full decomposition at one place.
The two arrows q and d are restriction and the residue quotient. -/

noncomputable section
namespace Gross.TwoPlaces

open Function
set_option autoImplicit false
set_option maxHeartbeats 540000

variable {H G T : Type} [Group H] [Group G] [CommGroup T]
variable (q : H →* G) (d : H →* T)

def Unramified : Prop :=
  ∀ x, d x = 1 → q x = 1 → x = 1

lemma inertia : commutator H ≤ d.ker := by
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]

lemma restrict (hq : Surjective q) : (commutator H).map q = commutator G := by
  rw [map_commutator_eq,MonoidHom.range_eq_top.mpr hq,commutator_def]

variable {q d}

theorem derived_iso (hq : Surjective q) (h : Unramified q d) :
    Set.BijOn q (commutator H) (commutator G) := by
  have he := restrict q hq
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rw [← he]
    exact ⟨x,hx,rfl⟩
  · intro x hx y hy hxy
    apply mul_inv_eq_one.mp
    apply h
    · exact inertia d ((commutator H).mul_mem hx ((commutator H).inv_mem hy))
    · rw [map_mul,map_inv,hxy,mul_inv_cancel]
  · intro y hy
    rw [← he] at hy
    exact hy

theorem central (h : Unramified q d) (x : H) (hx : q x = 1) (y : H) :
    x*y = y*x := by
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply h
  · rw [map_commutatorElement,commutatorElement_eq_one_iff_mul_comm,mul_comm]
  · rw [map_commutatorElement,hx,commutatorElement_eq_one_iff_mul_comm,one_mul,mul_one]

/-- Every lift over the derived subgroup has a unique decomposition
as a kernel element times a derived element. -/
theorem factor (hq : Surjective q) (h : Unramified q d) (x : H)
    (hx : q x ∈ commutator G) :
    ∃! y : H, y ∈ q.ker ∧ y⁻¹ * x ∈ commutator H := by
  obtain ⟨z,hz,he⟩ := (derived_iso hq h).2.2 hx
  have h1 : x * z⁻¹ ∈ q.ker := by
    rw [MonoidHom.mem_ker,map_mul,map_inv,he,mul_inv_cancel]
  have h2 : (x * z⁻¹)⁻¹ * x = z := by
    rw [mul_inv_rev,inv_inv,mul_assoc,inv_mul_cancel,mul_one]
  refine ⟨x*z⁻¹,⟨h1,by rw [h2]; exact hz⟩,?_⟩
  rintro y ⟨hy,hy'⟩
  have hy1 : q y = 1 := hy
  have h3 : y⁻¹ * x = (x * z⁻¹)⁻¹ * x := by
    rw [h2]
    apply (derived_iso hq h).2.1 hy' hz
    rw [map_mul,map_inv,hy1,inv_one,one_mul,he]
  exact inv_injective (mul_right_cancel h3)

/-- Restricting to a subgroup J of the abelian tower. If the two
coordinates have a common quotient with precisely the axial kernel
on the projected lattice, the same quotient on J kills exactly the
sum of its two inertia subgroups. -/
theorem axial {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
    [AddCommGroup C] [AddCommGroup D] (f : A →+ B) (g : A →+ C) (e : B →+ D)
    (hz : ∀ x, e (f x) = 0 ↔ ∃ y, g y = 0 ∧ f y = f x) :
    (e.comp f).ker = f.ker ⊔ g.ker := by
  ext x
  rw [AddMonoidHom.mem_ker,AddMonoidHom.comp_apply,hz,AddSubgroup.mem_sup]
  constructor
  · rintro ⟨y,hy,he⟩
    exact ⟨x-y,by rw [AddMonoidHom.mem_ker,map_sub,he,sub_self],y,hy,sub_add_cancel x y⟩
  rintro ⟨a,ha,b,hb,rfl⟩
  exact ⟨b,hb,by rw [map_add,show f a = 0 from ha,zero_add]⟩

end Gross.TwoPlaces
