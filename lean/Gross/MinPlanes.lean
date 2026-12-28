import Gross.MinClass

/-! The minimum is attained exactly on the counted spans, with a retraction at every level. -/

noncomputable section
namespace Gross.Minimum

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000

open Module Submodule Function Frame Layer Triple
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

def comb (x y : Vec R) : (R × R) →ₗ[R] Vec R where
  toFun := mix x y
  map_add' v w := by
    funext i
    simp only [mix,Prod.fst_add,Prod.snd_add,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  map_smul' a v := by
    funext i
    change (a*v.1)*x i + (a*v.2)*y i = a*(v.1*x i+v.2*y i)
    ring

variable {n : ℕ}

theorem split_span (x y : Vec (Coeff n)) :
    Injective (mix x y) ↔ ∃ f : Vec (Coeff n) →ₗ[Coeff n] (Coeff n × Coeff n),
        LeftInverse f (mix x y) := by
  constructor
  · intro h
    obtain ⟨a,ha⟩ := (extend_scalars (101^(n+1))).extension_property
      (comb x y) h (LinearMap.fst _ _ _)
    obtain ⟨b,hb⟩ := (extend_scalars (101^(n+1))).extension_property
      (comb x y) h (LinearMap.snd _ _ _)
    exact ⟨a.prod b,fun u => Prod.ext (LinearMap.congr_fun ha u) (LinearMap.congr_fun hb u)⟩
  rintro ⟨_,h⟩
  exact h.injective

def LayerSet (S : Set (Vec R)) := ∃ x y, Injective (mix x y) ∧ S = rowSpan x y

variable {D : M4 (Coeff n)} (B : Data D)
    (A : Set (Vec (Coeff n)) → Type) [∀ H, AddCommGroup (A H)] [∀ H, Finite (A H)]

def Models : Prop :=
  ∀ x y, Injective (mix x y) → Comparison B x y (A (rowSpan x y))

def sizes (A : Set (Vec (Coeff n)) → Type) :=
  {m : ℕ | ∃ S, LayerSet S ∧ Nat.card (A S) = m}

abbrev Attaining (A : Set (Vec (Coeff n)) → Type) :=
  {S // LayerSet S ∧ Nat.card (A S) = 101^(3*(n+1))}

variable {s : Bool} (h : Fits (atPrime n) s B) (hc : Models B A)

include h hc in
lemma counted :
    Nat.card (Attaining A) = number s * 101^(4*n) := by
  rw [← count_all B h]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro H
  constructor
  · rintro ⟨⟨x,y,hi,rfl⟩,he⟩
    exact ⟨x,y,(class_size B h (hc x y hi)).2.1.mp he,rfl⟩
  rintro ⟨x,y,ht,rfl⟩
  have hi := changes_unique B ht
  exact ⟨⟨x,y,hi,rfl⟩,(class_size B h (hc x y hi)).2.1.mpr ht⟩

include h hc in
theorem minimum :
    IsLeast (sizes A) (101^(3*(n+1))) ∧
    (∀ S, LayerSet S → Nat.card (A S) = 101^(3*(n+1)) →
      Nonempty (A S ≃+ Cube (Coeff n))) ∧
    Nat.card (Attaining A) = number s * 101^(4*n) := by
  have cnt := counted B A h hc
  refine ⟨⟨?_,?_⟩,?_,cnt⟩
  · have hp : 0 < Nat.card (Attaining A) := by
      rw [cnt]
      exact Nat.mul_pos (by cases s <;> decide) (by positivity)
    obtain ⟨⟨S,hS,he⟩⟩ := (Nat.card_pos_iff.mp hp).1
    exact ⟨S,hS,he⟩
  · rintro m ⟨S,⟨x,y,hi,rfl⟩,rfl⟩
    exact (class_size B h (hc x y hi)).1
  rintro S ⟨x,y,hi,rfl⟩ hS
  exact (class_size B h (hc x y hi)).2.2 hS

theorem ordinary (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ B : Data M, ∀ (n : ℕ) (A : Set (Vec (Coeff n)) → Type)
          [∀ H, AddCommGroup (A H)] [∀ H, Finite (A H)],
        Models (B.map (atLevel n)) A →
        IsLeast (sizes A) (101^(3*(n+1))) ∧
        (∀ S, LayerSet S → Nat.card (A S) = 101^(3*(n+1)) →
          Nonempty (A S ≃+ Cube (Coeff n))) ∧
        Nat.card (Attaining A) =
          (if s then 101*100*(101^2-1) else 101*102*(101^2+1)) * 101^(4*n) := by
  obtain ⟨L,hd,he⟩ := Twin.lower s (LogLimit.normalized 101)
  obtain ⟨V,h⟩ := Data.exists_lift red s L hd
  exact ⟨L,he,V,fun n A _ _ hc => minimum _ A (h.change n) hc⟩

end Gross.Minimum
