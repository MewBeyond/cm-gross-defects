import Gross.NormCoordinate

/-! Local vanishing of alternating forms on the quotient itself. -/

noncomputable section
namespace Gross.Norm

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
variable {R : Type} [CommRing R] {M : M4 R}

abbrev Gal {R : Type} [CommRing R] (N : Submodule R (Point R)) :=
  Point R ⧸ N

variable (M : M4 R) (N : Submodule R (Point R))

/-- Alternating forms on the finite quotient. It suffices to test one
pair of generators for each decomposition image. -/
def onGroup : Submodule R (Gal N → Gal N → R) where
  carrier := {f | laws f ∧ ∀ i s, f (N.mkQ (inertia i s)) (N.mkQ (other M i s)) = 0}
  zero_mem' := ⟨⟨fun _ => rfl,fun _ _ => (neg_zero).symm,
    fun _ _ _ _ => by simp⟩,fun _ _ => rfl⟩
  smul_mem' := by
    rintro c f ⟨⟨ha,hb,hc⟩,hd⟩
    refine ⟨⟨fun x => ?_,fun x y => ?_,fun w v x d => ?_⟩,fun i s => ?_⟩
    · simp [ha]
    · simp only [Pi.smul_apply,smul_eq_mul,hb x y,mul_neg]
    · simp only [Pi.smul_apply,smul_eq_mul,hc]
      ring
    · simp only [Pi.smul_apply,hd i s,smul_zero]
  add_mem' := by
    rintro f g ⟨⟨ha,hb,hc⟩,hd⟩ ⟨⟨he,hf,hg⟩,hh⟩
    refine ⟨⟨fun x => ?_,fun x y => ?_,fun w v x d => ?_⟩,fun i s => ?_⟩
    · simp [ha,he]
    · simp only [Pi.add_apply,hb x y,hf x y]; ring
    · simp only [Pi.add_apply,hc,hg]; ring
    · simp only [Pi.add_apply,hd i s,hh i s,add_zero]

def lift (x : Gal N) := (N.mkQ_surjective x).choose

lemma same {P : Coords R} (h : P ∈ obstruction M N) {v x : Point R}
    (he : N.mkQ v = N.mkQ x) (w : Point R) :
    applyForm P w v = applyForm P w x := by
  have hv : v-x ∈ N := by
    rw [← N.ker_mkQ,LinearMap.mem_ker,map_sub,he,sub_self]
  have e := form_right P w (v-x) x 1
  rw [one_smul,sub_add_cancel,h.2 _ hv w,one_mul,zero_add] at e
  exact e

def down (P : Coords R) (x y : Gal N) := applyForm P (lift N x) (lift N y)

lemma down_at {P : Coords R} (h : P ∈ obstruction M N) (x y : Point R) :
    down N P (N.mkQ x) (N.mkQ y) = applyForm P x y := by
  have e (u : Point R) : N.mkQ (lift N (N.mkQ u)) = N.mkQ u :=
    (N.mkQ_surjective (N.mkQ u)).choose_spec
  rw [down,same M N h (e y),form_skew,same M N h (e x),form_skew P y,neg_neg]

lemma down_mem {P : Coords R} (h : P ∈ obstruction M N) : down N P ∈ onGroup M N := by
  refine ⟨⟨fun _ => form_alt _ _,fun _ _ => form_skew P _ _,?_⟩,
    fun i s => (down_at M N h _ _).trans (h.1 i s)⟩
  intro w v x c
  obtain ⟨a,rfl⟩ := N.mkQ_surjective w
  obtain ⟨b,rfl⟩ := N.mkQ_surjective v
  obtain ⟨d,rfl⟩ := N.mkQ_surjective x
  rw [← map_smul,← map_add,down_at M N h,down_at M N h,down_at M N h,form_right]

def descend : ↥(obstruction M N) →ₗ[R] ↥(onGroup M N) where
  toFun P := ⟨down N P.val,down_mem M N P.property⟩
  map_add' P Q := Subtype.ext (funext fun _ => funext fun _ => form_add P.val Q.val _ _)
  map_smul' c P := Subtype.ext (funext fun _ => funext fun _ => form_mul P.val _ _ c)

theorem descent : Nonempty (↥(obstruction M N) ≃ₗ[R] ↥(onGroup M N)) := by
  refine ⟨LinearEquiv.ofBijective (descend M N) ⟨?_,?_⟩⟩
  · rintro ⟨P,hp⟩ ⟨Q,hq⟩ e
    have he : down N P = down N Q := congrArg Subtype.val e
    apply Subtype.ext
    change P = Q
    have hh : applyForm P = applyForm Q := by
      funext x y
      rw [← down_at M N hp,← down_at M N hq,he]
    exact (back P).symm.trans ((congrArg recover hh).trans (back Q))
  · rintro ⟨f,hf⟩
    let g := fun x y => f (N.mkQ x) (N.mkQ y)
    have hg : laws g := by
      refine ⟨fun _ => hf.1.1 _,fun _ _ => hf.1.2.1 _ _,?_⟩
      intro w v x c
      unfold g
      rw [map_add,map_smul,hf.1.2.2]
    have hm : recover g ∈ obstruction M N := by
      constructor
      · intro i s
        rw [reconstruct hg]
        exact hf.2 i s
      intro w hw v
      have hw' : N.mkQ w = 0 := LinearMap.mem_ker.mp (by rw [N.ker_mkQ];exact hw)
      rw [reconstruct hg]
      unfold g
      rw [hw',at_zero hf.1]
    refine ⟨⟨recover g,hm⟩,Subtype.ext ?_⟩
    change down N (recover g) = f
    funext x y
    obtain ⟨a,rfl⟩ := N.mkQ_surjective x
    obtain ⟨b,rfl⟩ := N.mkQ_surjective y
    rw [down_at M N hm,reconstruct hg]

end Gross.Norm
