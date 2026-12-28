import Gross.Split

/-!
Delete the columns on which the given direction vanishes. Keep extra
equations at the indices where both local coordinates vanish.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false

variable {K S Z I : Type*} [Field K]

def target (d : S → K) : (S → K) →ₗ[K] (S ⊕ Z → K) :=
  LinearMap.pi (Sum.elim (fun i => d i • LinearMap.proj i) fun _ => 0)

def solution [Fintype S] (B : Matrix (S ⊕ Z) S K) (d : S → K) :=
  LinearMap.ker (B.mulVecLin - target d)

lemma solve [Fintype S] {B : Matrix (S ⊕ Z) S K} {d v : S → K} :
    v ∈ solution B d ↔ ∀ i, (∑ j, B i j * v j) = target (Z := Z) d v i := by
  rw [solution,LinearMap.mem_ker,LinearMap.sub_apply,sub_eq_zero,funext_iff]
  rfl

abbrev Active (x : I → K) := {i : I // x i ≠ 0}
abbrev Silent (A : (I → K) →ₗ[K] (I → K)) (x : I → K) := {i : I // x i = 0 ∧ A x i = 0}

variable [Fintype I]
variable (R : Matrix I I K) (x : I → K)

def liveRow : Active x ⊕ Silent R.mulVecLin x → I :=
  Sum.elim Subtype.val Subtype.val

lemma live_inj : Function.Injective (liveRow R x) := by
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (Subtype.ext h)
  · exact (a.2 ((congrArg x (show a.val = b.val from h)).trans b.2.1)).elim
  · exact (b.2 ((congrArg x (show b.val = a.val from h.symm)).trans a.2.1)).elim
  · exact congrArg Sum.inr (Subtype.ext h)

def block : Matrix (Active x ⊕ Silent R.mulVecLin x) (Active x) K :=
  R.submatrix (liveRow R x) Subtype.val

def ratio (i : Active x) : K := R.mulVecLin x i / x i

def keep (x y : I → K) : Active x → K := fun i => y i
def pad (x : I → K) (w : Active x → K) (i : I) : K :=
  if h : x i ≠ 0 then w ⟨i,h⟩ else 0

omit [Fintype I] in
lemma keep_pad (w : Active x → K) : keep x (pad x w) = w := by
  funext i
  simp [keep,pad,i.2]

lemma row_restrict {y : I → K} (hy : ∀ i, x i = 0 → y i = 0) (r : I) :
    (∑ j : Active x, R r j.val * y j.val) = R.mulVecLin y r := by
  change _ = ∑ j, R r j * y j
  rw [← Fintype.sum_subtype_add_sum_subtype (fun j => x j ≠ 0) (fun j => R r j * y j)]
  have e : (∑ j : {j // ¬ x j ≠ 0}, R r j.val * y j.val) = 0 := by
    exact Finset.sum_eq_zero fun j _ => by rw [hy _ (not_not.mp j.2),mul_zero]
  rw [e,add_zero]

lemma drops {y : I → K} (h : y ∈ fiber (localPair R.mulVecLin) x) :
    ∀ i, x i = 0 → y i = 0 := by
  intro i hi
  obtain ⟨a,ha⟩ := h i
  have eq : y i = a * x i := congrArg Prod.fst ha
  rw [eq,hi,mul_zero]

lemma restricted_iff {y : I → K} (hy : ∀ i, x i = 0 → y i = 0) :
    y ∈ fiber (localPair R.mulVecLin) x ↔
    keep x y ∈ solution (block R x) (ratio R x) := by
  rw [solve]
  have e (r : Active x ⊕ Silent R.mulVecLin x) :
      (∑ j, block R x r j * keep x y j) = R.mulVecLin y (liveRow R x r) :=
    row_restrict R x hy _
  simp_rw [e]
  constructor
  · intro h r
    obtain ⟨a,ha⟩ := h (liveRow R x r)
    have ha₁ : y (liveRow R x r) = a * x (liveRow R x r) := congrArg Prod.fst ha
    have ha₂ : R.mulVecLin y (liveRow R x r) = a * R.mulVecLin x (liveRow R x r) :=
      congrArg Prod.snd ha
    cases r with
    | inl i =>
      change R.mulVecLin y i = R.mulVecLin x i / x i * y i
      change y i = a * x i at ha₁
      change R.mulVecLin y i = a * R.mulVecLin x i at ha₂
      rw [ha₂,ha₁,mul_left_comm,div_mul_cancel₀ _ i.2]
    | inr i =>
      change R.mulVecLin y i = 0
      exact ha₂.trans (by rw [show liveRow R x (.inr i) = i.val from rfl,i.2.2,mul_zero])
  · intro h i
    by_cases hi : x i = 0
    · by_cases ht : R.mulVecLin x i = 0
      · have he : R.mulVecLin y i = 0 := h (.inr ⟨i,hi,ht⟩)
        exact ⟨0,Prod.ext (by simp [hy i hi]) (by simp [he])⟩
      · apply of_cross
        · exact fun e' => ht (congrArg Prod.snd e')
        · simp [hi,hy i hi]
    · have he : R.mulVecLin y i = R.mulVecLin x i / x i * y i := h (.inl ⟨i,hi⟩)
      apply of_cross
      · exact fun e' => hi (congrArg Prod.fst e')
      · rw [localPair_apply,localPair_apply]
        change x i * R.mulVecLin y i = R.mulVecLin x i * y i
        rw [he,← mul_assoc,mul_div_cancel₀ _ hi]

def restrictEquiv :
    fiber (localPair R.mulVecLin) x ≃ₗ[K] solution (block R x) (ratio R x) where
  toFun y := ⟨keep x y.val,(restricted_iff R x (drops R x y.2)).mp y.2⟩
  invFun w := ⟨pad x w.val,(restricted_iff R x (fun i h => by simp [pad,h])).mpr
    (by rw [keep_pad]; exact w.2)⟩
  left_inv y := Subtype.ext (by
    funext i
    change pad x (keep x y.val) i = y.val i
    by_cases hi : x i = 0
    · simp [pad,hi,drops R x y.2 i hi]
    · simp [pad,hi,keep])
  right_inv w := Subtype.ext (keep_pad x w.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem support_formula [CharZero K] (hinj : Function.Injective R.mulVecLin)
    (hx : x ≠ 0) : defect (signed R.mulVecLin) (0,x) + 1 =
    finrank K (solution (block R x) (ratio R x)) := by
  rw [anti hinj hx,← size_fiber _ hx,(restrictEquiv R x).finrank_eq]

end Gross
