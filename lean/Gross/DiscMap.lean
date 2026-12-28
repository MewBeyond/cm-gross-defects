import Gross.DiscFrame

/-! A residue diagram defined by three invertible matrices. All identities commute with change of scalars. -/

noncomputable section
namespace Gross.Disc

open Matrix Function Slice Submodule
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open PadicInt

variable {K T : Type} [CommRing K] [CommRing T]

structure Data (f : Fin 5 → D) (R : M14 K) (x : D → K) (B : Columns K)
    (A : M64 K) : Prop where
  w : IsUnit (augment f R x)
  hb : augment f R x * B = lower K
  p : IsUnit (front R B)
  ha : front R B * A = -back R B

variable {R : M14 K} {x : D → K} {B : Columns K} {A : M64 K} {f : Fin 5 → D}

lemma equation_map {n m : Type} [Fintype n] (φ : K →+* T) (U : Matrix n n K)
    (V : Matrix n m K) : (U * V).map φ = U.map φ * V.map φ := Matrix.map_mul

lemma Data.map (φ : K →+* T) (h : Data f R x B A) :
    Data f (R.map φ) (φ ∘ x) (B.map φ) (A.map φ) := by
  have e : (augment f R x).map φ = augment f (R.map φ) (φ ∘ x) := map_augment _ _ _ _
  refine ⟨?_,?_,?_,?_⟩
  · rw [← e]
    exact h.w.map φ.mapMatrix
  · rw [← e,← equation_map,h.hb,map_lower]
  · rw [← map_front]
    exact h.p.map φ.mapMatrix
  rw [← map_front,← map_back,← equation_map,h.ha]
  ext i j
  simp

lemma vec_map (φ : K →+* T) {t : K} (h : pencil R *ᵥ x = rhs t) :
    pencil (R.map φ) *ᵥ (φ ∘ x) = rhs (φ t) := by
  have e : (pencil R).map φ = pencil (R.map φ) := map_pencil _ _
  rw [← e,← map_rhs]
  funext i
  exact (φ.map_mulVec (pencil R) x i).symm.trans (congrArg φ (congrFun h i))

lemma unique_coordinates {t : K} (hp : IsUnit (pencil R))
    (hx : pencil R *ᵥ x = rhs t) :
    (pencil R)⁻¹ *ᵥ rhs t = x := by
  rw [← hx,mulVec_mulVec,Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hp),
    one_mulVec]

lemma solve_columns {n m : Type} [Fintype n] [DecidableEq n] {M : Matrix n n ℤ_[233]}
    {N : Matrix n m ℤ_[233]} {Y : Matrix n m F}
    (hm : IsUnit (M.map toZMod)) (he : M.map toZMod * Y = N.map toZMod) :
    ∃ X, M * X = N ∧ X.map toZMod = Y := by
  have h := Gross.Frame.unit_lift hm
  have hd := (Matrix.isUnit_iff_isUnit_det M).mp h
  refine ⟨M⁻¹ * N,Matrix.mul_nonsing_inv_cancel_left _ _ hd,?_⟩
  have h' := Matrix.mul_nonsing_inv_cancel_left M N hd
  let E := M.map toZMod
  have u : E⁻¹ * E = 1 := Matrix.nonsing_inv_mul E ((Matrix.isUnit_iff_isUnit_det E).mp hm)
  calc
    _ = E⁻¹ * (E * (M⁻¹ * N).map toZMod) := by rw [← Matrix.mul_assoc,u,Matrix.one_mul]
    _ = E⁻¹ * (E * Y) := by unfold E; rw [← equation_map,h',he]
    _ = Y := by rw [← Matrix.mul_assoc,u,Matrix.one_mul]

lemma lift_data {M : M14 ℤ_[233]} {v : D → ℤ_[233]}
    {B₀ : Columns F} {A₀ : M64 F} (h : Data f (M.map toZMod) (toZMod ∘ v) B₀ A₀) :
    ∃ B A, Data f M v B A ∧ A.map toZMod = A₀ := by
  have e : (augment f M v).map toZMod =
      augment f (M.map toZMod) (toZMod ∘ v) := map_augment _ _ _ _
  have hw : IsUnit ((augment f M v).map toZMod) := e.symm ▸ h.w
  obtain ⟨B,hb,eb⟩ := solve_columns (N := lower ℤ_[233]) (Y := B₀) hw
    (by rw [e,map_lower,h.hb])
  have hp : IsUnit ((front M B).map toZMod) := by rw [map_front,eb]; exact h.p
  obtain ⟨A,ha,ea⟩ := solve_columns (N := -back M B) (Y := A₀) hp (by
    have en : (-back M B).map toZMod = -(back M B).map toZMod := by ext; simp
    rw [en,map_front,map_back,eb,h.ha])
  exact ⟨_,_,⟨Gross.Frame.unit_lift hw,hb,Gross.Frame.unit_lift hp,ha⟩,ea⟩

end Gross.Disc
