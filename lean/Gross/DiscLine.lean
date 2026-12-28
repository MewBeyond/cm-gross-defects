import Gross.DiscMap

/-! From two finite diagrams to the local closure for every lift of the regulator. -/

noncomputable section
namespace Gross.Disc

open Matrix Function Slice Submodule
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

open PadicInt

abbrev Local := ℚ_[233]
abbrev Integral := ℤ_[233]

def parameter (M : M14 Integral) (t : Local) : Local × (D → Local) :=
  (0,(pencil (M.map (incl 233)))⁻¹ *ᵥ rhs t)

def Diagram (t : F) (A : Coeff F) : Prop :=
  ∃ x f B, pencil residue *ᵥ x = rhs t ∧ Data f residue x B (Matrix.of A)

variable {M : M14 Integral} {t : Integral} {A : Coeff F}

lemma line_equation (hp : IsUnit (pencil M)) (s : Local) :
    pencil (M.map (incl 233)) *ᵥ (parameter M s).2 = rhs s := by
  have h : IsUnit (pencil (M.map (incl 233))) := by
    have e : (pencil M).map (incl 233) = pencil (M.map (incl 233)) := map_pencil _ _
    rw [← e]
    exact hp.map (incl 233).mapMatrix
  change _ *ᵥ (_ *ᵥ rhs s) = rhs s
  rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp h),one_mulVec]

lemma parameter_ne (hp : IsUnit (pencil M)) (s : Local) : parameter M s ≠ 0 := by
  have h := (marked _ _ _ (line_equation hp s)).2.2
  exact fun he => one_ne_zero (h.symm.trans (congrFun (congrArg Prod.snd he) 13))

lemma diagram_lift (hm : M.map toZMod = residue) (hr : IsUnit M) (hp : IsUnit (pencil M))
    (hp₀ : IsUnit (pencil residue)) (d : Diagram (toZMod t) A) :
    HasChart (signed (M.map (incl 233)).mulVecLin) (parameter M (incl 233 t)) A := by
  obtain ⟨x,f,B,hx,h⟩ := d
  let u := (pencil M)⁻¹ *ᵥ rhs t
  have hu : pencil M *ᵥ u = rhs t := by
    unfold u
    rw [mulVec_mulVec,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hp),one_mulVec]
  have hf := vec_map toZMod hu
  rw [hm] at hf
  have e : toZMod ∘ u = x :=
    (unique_coordinates hp₀ hf).symm.trans (unique_coordinates hp₀ hx)
  obtain ⟨B',A',h',hA⟩ := lift_data (M := M) (v := u) (f := f)
    (B₀ := B) (A₀ := Matrix.of A) (by rw [hm,e]; exact h)
  have hq := h'.map (incl 233)
  have he := vec_map (incl 233) hu
  have hreg : IsUnit (M.map (incl 233)) := hr.map (incl 233).mapMatrix
  have huq : IsUnit (pencil (M.map (incl 233))) := by
    have hφ : (pencil M).map (incl 233) = pencil (M.map (incl 233)) := map_pencil _ _
    rw [← hφ]
    exact hp.map (incl 233).mapMatrix
  unfold parameter
  rw [unique_coordinates huq he]
  exact ⟨_,complementary he hreg hq.w hq.hb,A',
    congrArg (fun a : M64 F => fun i j => a i j) hA,
    ⟨frame_of he hq.w hq.hb hq.ha hq.p⟩⟩

theorem transfer (hr₀ : IsUnit residue) (hp₀ : IsUnit (pencil residue))
    (d₀ : Diagram 0 (good F)) (d₁ : Diagram 1 (bad F)) (hm : M.map toZMod = residue) :
    ¬ Test Local {t | parameter M t ∈ closure
      {v | v ≠ 0 ∧ 2 ≤ defect (signed (M.map (incl 233)).mulVecLin) v}} := by
  have hr : IsUnit M := Gross.Frame.unit_lift (by change IsUnit (M.map toZMod); rw [hm]; exact hr₀)
  have hp : IsUnit (pencil M) := by
    apply Gross.Frame.unit_lift
    have e : (pencil M).map toZMod = pencil (M.map toZMod) := map_pencil _ _
    change IsUnit ((pencil M).map toZMod)
    rw [e,hm]
    exact hp₀
  apply two_discs (separates_signed _) (parameter M) (parameter_ne hp)
  · exact fun t ht => diagram_lift hm hr hp hp₀ (by rw [ht]; exact d₀)
  exact fun t ht => diagram_lift hm hr hp hp₀ (by rw [ht]; exact d₁)

end Gross.Disc
