import Gross.TwinDiagonal

/-! The two diagonal spaces are distinguished intrinsically.
Any rational isomorphism transports all principal relations. -/

noncomputable section
namespace Gross.Twin

open Module Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 50000

theorem has_positive : ∃ w : diagonal true, w ≠ 0 ∧ defectAt true w = 1 := by
  obtain ⟨e,he,B,T,_,z,_,_,_,_,_,h⟩ := split_side
  obtain ⟨t,ht⟩ := Infinite.exists_notMem_finset (Lines.deleted (T.valAt z))
  let x := B.coord.symm (Lines.point z t)
  have hp : Lines.point z t ≠ 0 := by cases t <;> simp [Lines.point]
  have hx : x ≠ 0 := (map_ne_zero_iff _ B.coord.symm.injective).mpr hp
  have hv : ((0,x) : Dir) ≠ 0 := fun g => hx (congrArg Prod.snd g)
  refine ⟨e (0,x),(map_ne_zero_iff _ e.injective).mpr hv,?_⟩
  rw [he _ hv,h _ _ hv,if_pos]
  exact ⟨rfl,Or.inl ⟨t,ht,1,one_ne_zero,by simp [x]⟩⟩

variable (e : K false ≃ₐ[ℚ] K true)

lemma map_clear {x : K false} (h : Clear false x) : Clear true (e x) := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by simpa [map_ofNat] using hn.map e.toAlgHom⟩

lemma map_unit {x : K false} (h : PUnit false x) : PUnit true (e x) :=
  ⟨(map_ne_zero_iff _ e.injective).mpr h.nz,map_clear e h.num,
    by rw [← map_inv₀]; exact map_clear e h.den⟩

def target (i : Tag) := (emb false i).comp e.symm.toAlgHom

def reindex (i : Tag) : Tag := ((all_embeddings true).2 (target e i)).choose

lemma reindex_eq (i : Tag) : emb true (reindex e i) = target e i :=
  ((all_embeddings true).2 (target e i)).choose_spec

lemma reindex_apply (i : Tag) (x : K false) :
    emb true (reindex e i) (e x) = emb false i x := by
  rw [reindex_eq]
  change emb false i (e.symm (e x)) = _
  rw [AlgEquiv.symm_apply_apply]

lemma reindex_bij : Bijective (reindex e) := by
  apply Finite.injective_iff_bijective.mp
  intro i j h
  apply emb_inj
  apply AlgHom.ext
  intro x
  rw [← reindex_apply e,← reindex_apply e j,h]

def transport : diagonal true →ₗ[Qp] diagonal false where
  toFun f := ⟨fun i => f.val (reindex e i),fun i => f.property.1 _,by
    intro x hx
    refine Eq.trans ?_ (f.property.2 _ (map_unit e hx))
    refine Fintype.sum_equiv (Equiv.ofBijective _ (reindex_bij e)) _ _ ?_
    intro i
    exact congrArg (f.val (reindex e i)) (reindex_apply e i x).symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma transport_inj : Injective (transport e) := by
  intro v w h
  apply Subtype.ext
  funext i
  obtain ⟨j,rfl⟩ := (reindex_bij e).2 i
  exact congrFun (congrArg Subtype.val h) j

lemma localization_mono {F X Y Z I : Type} [Field F] [AddCommGroup X]
    [Module F X] [AddCommGroup Y] [Module F Y] [AddCommGroup Z] [Module F Z]
    (L : I → X →ₗ[F] Z) (M : I → Y →ₗ[F] Z)
    (f : X →ₗ[F] Y) (hi : Injective f) (j : I → I)
    (naturality : ∀ i w, M i (f w) = L (j i) w)
    [FiniteDimensional F X] [FiniteDimensional F Y] (w : X) (hw : w ≠ 0) :
    finrank F (LinearMap.ker (localization L w)) ≤
    finrank F (LinearMap.ker (localization M (f w))) := by
  rw [quotient_formula _ _ hw,quotient_formula _ _ ((map_ne_zero_iff _ hi).mpr hw)]
  let F₀ := f.comp (fiber L w).subtype
  have hj : Injective F₀ := hi.comp (fiber L w).subtype_injective
  have hl : LinearMap.range F₀ ≤ fiber M (f w) := by
    rintro _ ⟨y,rfl⟩
    intro i
    change Along F (M i (f w)) (M i (f y.val))
    rw [naturality,naturality]
    exact y.property (j i)
  exact Nat.sub_le_sub_right ((LinearMap.finrank_range_of_inj hj).symm.le.trans
    (Submodule.finrank_mono hl)) 1

lemma comp_apply (s : Bool) (i : Tag) (w : diagonal s) :
    component s i w = w.val i := rfl

lemma tr_apply (w : diagonal true) (i : Tag) :
    (transport e w).val i = w.val (reindex e i) := rfl

lemma tr_square (i : Tag) (w : diagonal true) :
    component false i (transport e w) = component true (reindex e i) w :=
  (comp_apply false i (transport e w)).trans
    ((tr_apply e w i).trans (comp_apply true (reindex e i) w).symm)

lemma preserves (w : diagonal true) (hw : w ≠ 0) :
    defectAt true w ≤ defectAt false (transport e w) := by
  letI := finite true
  letI := finite false
  exact localization_mono (component true) (component false) (transport e)
    (transport_inj e) (reindex e) (tr_square e) w hw

theorem nonisomorphic : IsEmpty (K false ≃ₐ[ℚ] K true) := by
  constructor
  intro f
  obtain ⟨w,hw,h₁⟩ := has_positive
  have hf := (map_ne_zero_iff _ (transport_inj f)).mpr hw
  have h₀ := empty_side _ hf
  have h := preserves f w hw
  rw [h₁,h₀] at h
  exact Nat.not_succ_le_zero 0 h

end Gross.Twin
