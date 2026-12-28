import Gross.DiscWedge

/-! The five coordinates of the complement, and the direct sum on the signed space. -/

noncomputable section
namespace Gross.Disc

open Matrix Function Slice Submodule
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {R : M14 K} {x y : D → K}
  {B : Columns K} {f : Fin 5 → D} {t : K}

def vanishes (R : M14 K) (x y : D → K) : Prop :=
  ∀ i, x (live i) * (R *ᵥ y) (live i) = (R *ᵥ x) (live i) * y (live i)

lemma rows_eq (u : Five K) :
    augment f R x *ᵥ y = lower K *ᵥ u ↔
    vanishes R x y ∧ y 13 = 0 ∧ ∀ i, y (f i) = u i := by
  have nz (w : Fin 5 → K) : (0:Fin 5 → K) ⬝ᵥ w = 0 := zero_dotProduct _
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · have hr (j : Fin 8) (hj : active R x (live j) ⬝ᵥ y = (0:Fin 5 → K) ⬝ᵥ u) :
          x (live j) * (R *ᵥ y) (live j) = (R *ᵥ x) (live j) * y (live j) :=
        sub_eq_zero.mp ((active_dot R x y _).symm.trans (hj.trans (nz _)))
      intro i
      fin_cases i
      · exact hr 0 (congrFun h 0)
      · exact hr 1 (congrFun h 1)
      · exact hr 2 (congrFun h 2)
      · exact hr 3 (congrFun h 3)
      · exact hr 4 (congrFun h 4)
      · exact hr 5 (congrFun h 5)
      · exact hr 6 (congrFun h 6)
      · exact hr 7 (congrFun h 7)
    · exact (row_dot 13 y).symm.trans ((congrFun h 8).trans (nz _))
    intro i
    fin_cases i
    · exact (row_dot (f 0) y).symm.trans ((congrFun h 9).trans (row_dot 0 u))
    · exact (row_dot (f 1) y).symm.trans ((congrFun h 10).trans (row_dot 1 u))
    · exact (row_dot (f 2) y).symm.trans ((congrFun h 11).trans (row_dot 2 u))
    · exact (row_dot (f 3) y).symm.trans ((congrFun h 12).trans (row_dot 3 u))
    · exact (row_dot (f 4) y).symm.trans ((congrFun h 13).trans (row_dot 4 u))
  rintro ⟨h,h13,hf⟩
  have hr (j : Fin 8) : active R x (live j) ⬝ᵥ y = (0:Fin 5 → K) ⬝ᵥ u :=
    (active_dot R x y _).trans ((sub_eq_zero.mpr (h j)).trans (nz _).symm)
  have ht (j) : row (f j) ⬝ᵥ y = row j ⬝ᵥ u :=
    (row_dot _ _).trans ((hf j).trans (row_dot _ _).symm)
  funext i
  fin_cases i
  · exact hr 0
  · exact hr 1
  · exact hr 2
  · exact hr 3
  · exact hr 4
  · exact hr 5
  · exact hr 6
  · exact hr 7
  · exact (row_dot _ _).trans (h13.trans (nz _).symm)
  · exact ht 0
  · exact ht 1
  · exact ht 2
  · exact ht 3
  · exact ht 4

lemma kernel_row (h : pencil R *ᵥ x = rhs t) :
    y ∈ relaxed (localPair R.mulVecLin) x ↔ vanishes R x y := by
  have hz := (marked R x t h).1
  rw [mem_relaxed]
  constructor
  · exact fun hy i => hy (live i)
  intro hv i
  rcases partition i with ⟨z,rfl⟩|⟨j,rfl⟩
  · change x (silent z) * _ = (R *ᵥ x) (silent z) * _
    rw [(hz z).1,(hz z).2,zero_mul,zero_mul]
  exact hv j

lemma kernel_columns (h : pencil R *ᵥ x = rhs t)
    (hb : augment f R x * B = lower K) (u : Five K) :
    B *ᵥ u ∈ relaxed (localPair R.mulVecLin) x ∧
      (B *ᵥ u) 13 = 0 ∧ ∀ i, (B *ᵥ u) (f i) = u i := by
  rw [kernel_row h,← rows_eq]
  rw [mulVec_mulVec,hb]

def embed (B : Columns K) : Five K →ₗ[K] K × (D → K) :=
  (0 : Five K →ₗ[K] K).prod B.mulVecLin

lemma embed_apply (B : Columns K) (v : Five K) : embed B v = (0,B *ᵥ v) := rfl

lemma embed_injective (h : pencil R *ᵥ x = rhs t)
    (hb : augment f R x * B = lower K) : Injective (embed B) := by
  intro u v huv
  have he : B *ᵥ u = B *ᵥ v := congrArg Prod.snd huv
  funext i
  rw [← (kernel_columns h hb u).2.2 i,he,(kernel_columns h hb v).2.2]

variable [CharZero K]

lemma in_image (h : pencil R *ᵥ x = rhs t) (hr : IsUnit R)
    (hw : IsUnit (augment f R x)) (hb : augment f R x * B = lower K)
    (v : K × (D → K)) :
    v ∈ LinearMap.range (embed B) ↔
      v ∈ relaxed (signed R.mulVecLin) (0,x) ∧ v.2 13 = 0 := by
  have hx : x ≠ 0 := fun h0 =>
    one_ne_zero ((marked _ _ _ h).2.2.symm.trans (congrFun h0 13))
  obtain ⟨a,y⟩ := v
  rw [weak_minus (Matrix.mulVec_injective_iff_isUnit.mpr hr) hx]
  constructor
  · rintro ⟨u,he⟩
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj ((embed_apply B u).symm.trans he)
    subst a
    subst y
    have he := kernel_columns h hb u
    exact ⟨⟨rfl,he.1⟩,he.2.1⟩
  rintro ⟨⟨rfl,hy⟩,h13⟩
  let u := fun i => y (f i)
  refine ⟨u,Prod.ext rfl ?_⟩
  apply Matrix.mulVec_injective_iff_isUnit.mpr hw
  change _ *ᵥ (B *ᵥ u) = _ *ᵥ y
  rw [mulVec_mulVec,hb]
  exact ((rows_eq u).mpr ⟨(kernel_row h).mp hy,h13,fun _ => rfl⟩).symm

theorem complementary (h : pencil R *ᵥ x = rhs t) (hr : IsUnit R)
    (hw : IsUnit (augment f R x)) (hb : augment f R x * B = lower K) :
    Split (signed R.mulVecLin) (0,x) (LinearMap.range (embed B)) := by
  let e : K × (D → K) := (0,x)
  have hx : e.2 13 = 1 := (marked R x t h).2.2
  have hem : e ∈ relaxed (signed R.mulVecLin) e := mem_relaxed.mpr (fun i => cross (.refl _))
  constructor
  · apply le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).mpr hem)
      (fun v hv => ((in_image h hr hw hb v).mp hv).1))
    intro v hv
    let a := v.2 13
    refine mem_sup.mpr ⟨a • e,smul_mem _ _ (mem_span_singleton_self e),v-a • e,
      (in_image h hr hw hb _).mpr ⟨sub_mem hv (smul_mem _ _ hem),?_⟩,by abel⟩
    change v.2 13 - a * e.2 13 = 0
    rw [hx,mul_one,sub_self]
  apply eq_bot_iff.mpr
  intro v hv
  obtain ⟨a,ha⟩ := mem_span_singleton.mp hv.1
  have hc := ((in_image h hr hw hb v).mp hv.2).2
  rw [← ha] at hc
  change a * e.2 13 = 0 at hc
  rw [hx,mul_one] at hc
  rw [← ha,hc,zero_smul]
  exact zero_mem _

end Gross.Disc
