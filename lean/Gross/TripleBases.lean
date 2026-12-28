import Gross.TriplePair

/-! Quotient the ordered bases by invertible changes over the residue ring. -/

noncomputable section
namespace Gross.Triple

open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000

open Matrix Frame Function Layer
open scoped Twin
variable {R : Type} [CommRing R] {M : M4 R}

abbrev FramePair (R : Type) [CommRing R] :=
  {t : (R × R) × (R × R) // IsUnit (area t.1 t.2)}

def rowSpan (x y : Vec R) : Set (Vec R) := Set.range (mix x y)

variable (B : Data M)

abbrev Good := {u : Vec R × Vec R // test B u.1 u.2}

abbrev Planes := {S : Set (Vec R) // ∃ x y, test B x y ∧ S = rowSpan x y}

def quotient (u : Good B) : Planes B :=
  ⟨rowSpan u.val.1 u.val.2,u.val.1,u.val.2,u.2,rfl⟩

lemma change (x y : Vec R) {v w : R × R} (h : IsUnit (area v w)) :
    rowSpan (mix x y v) (mix x y w) = rowSpan x y := by
  ext u
  constructor
  · rintro ⟨⟨a,b⟩,rfl⟩
    refine ⟨(a*v.1+b*w.1,a*v.2+b*w.2),?_⟩
    funext i
    simp only [mix,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    ring
  · rintro ⟨⟨a,b⟩,rfl⟩
    obtain ⟨c,hc⟩ := Layer.select_scalar (b := a*w.2-b*w.1) h
    obtain ⟨d,hd⟩ := Layer.select_scalar (b := b*v.1-a*v.2) h
    refine ⟨(c,d),?_⟩
    funext i
    apply uncancel h
    simp only [mix,area,Pi.add_apply,Pi.smul_apply,smul_eq_mul] at hc hd ⊢
    linear_combination -(v.1*x i+v.2*y i)*hc - (w.1*x i+w.2*y i)*hd

lemma changes_unique {x y : Vec R} (h : test B x y) : Injective (mix x y) := by
  intro v w hv
  let a := pair B 1 0 x y
  let b := pair B 0 1 x y
  have hu : IsUnit (pf (-b) a (B.tail (-b) a)) := h
  have kill (r s : R) (ha : r*a=s*a) (hb : r*b=s*b) : r=s := by
    apply uncancel hu
    simp only [pf,Data.tail_at]
    linear_combination (-(B.A i₃)*b+a*B.D i₃)*(-hb)
      - (-b*B.A i₂+a*B.D i₂)*ha
      + (-b*B.A i₀+a*B.D i₀)*(-B.A i₁*hb+B.D i₁*ha)
  have fst (X Y) : v.1 * pair B X Y x y = w.1 * pair B X Y x y := by
    have he := congrArg (fun z => pair B X Y z y) hv
    simpa only [mix,left,left_smul,alternating,mul_zero,add_zero] using he
  have snd (X Y) : v.2 * pair B X Y x y = w.2 * pair B X Y x y := by
    have he := congrArg (fun z => eval B X Y x z) hv
    simp only [mix,map_add,map_smul,smul_eq_mul] at he
    change v.1*pair B X Y x x+v.2*pair B X Y x y =
      w.1*pair B X Y x x+w.2*pair B X Y x y at he
    simpa only [alternating,mul_zero,zero_add] using he
  exact Prod.ext (kill _ _ (fst 1 0) (fst 0 1)) (kill _ _ (snd 1 0) (snd 0 1))

abbrev Fiber (S : Planes B) := {p : Good B // quotient B p = S}

def place {x y : Vec R} (h : test B x y) (t : FramePair R) : Good B :=
  ⟨(mix x y t.val.1,mix x y t.val.2),(basis_test B _ _ _ _).mpr ⟨t.2,h⟩⟩

lemma fiber_count (S : Planes B) : Nat.card (Fiber B S) = Nat.card (FramePair R) := by
  obtain ⟨x,y,h,e⟩ := S.2
  let f : FramePair R → Fiber B S := fun t =>
    ⟨place B h t,Subtype.ext ((change x y t.2).trans e.symm)⟩
  symm
  apply Nat.card_congr
  refine Equiv.ofBijective f ⟨?_,?_⟩
  · intro t u he
    have hh : (mix x y t.val.1,mix x y t.val.2) = (mix x y u.val.1,mix x y u.val.2) :=
      congrArg (fun z : Fiber B S => z.val.val) he
    exact Subtype.ext (Prod.ext (changes_unique B h (congrArg Prod.fst hh))
      (changes_unique B h (congrArg Prod.snd hh)))
  · rintro ⟨⟨⟨u,v⟩,hg⟩,he⟩
    have hS : rowSpan u v = rowSpan x y := (congrArg Subtype.val he).trans e
    have hu : u ∈ rowSpan u v := ⟨(1,0),by simp [mix]⟩
    have hv : v ∈ rowSpan u v := ⟨(0,1),by simp [mix]⟩
    rw [hS] at hu hv
    obtain ⟨a,rfl⟩ := hu
    obtain ⟨b,rfl⟩ := hv
    exact ⟨⟨(a,b),((basis_test B _ _ _ _).mp hg).1⟩,Subtype.ext (Subtype.ext rfl)⟩

theorem plane_count [Finite R] :
    Nat.card (Good B) = Nat.card (Planes B) * Nat.card (FramePair R) := by
  letI := Fintype.ofFinite (Planes B)
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (quotient B)).symm,Nat.card_sigma]
  change (∑ i : Planes B, Nat.card (Fiber B i)) = _
  simp [fiber_count]

end Gross.Triple
