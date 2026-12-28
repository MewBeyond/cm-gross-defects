import Gross.LayerAvoid
import Gross.LayerDigits

/-! Two families of normalized representatives. The proof counts them
at once at all positive levels. -/

noncomputable section
namespace Gross.Layer

open Matrix Frame Function
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 700000
open scoped Twin

variable {R : Type} [CommRing R] {M : M4 R} {B : Data M} {ρ : ResidueMap R F}

abbrev Choices (ρ : ResidueMap R F) := Σ b : Bool, {t : R // Keep b (ρ.hom t)}

structure ChartRoots (ρ : ResidueMap R F) (B : Data M) where
  fit : Fits ρ true B
  z : Bool → R
  root : ∀ b, B.pol (z b) = 0
  residue : ∀ b, ρ.hom (z b) = label b

variable (h : ChartRoots ρ B)

def ChartRoots.code (h : ChartRoots ρ B) : Choices ρ → Hits M := fun w =>
  ⟨(0,B.graph (h.z w.1) w.2.val),rfl,
    B.realized _ _ ((h.fit.allowed (h.root _) (h.residue _) _).mpr w.2.property)⟩

lemma ChartRoots.unique : Injective h.code := by
  rintro ⟨i,t,ht⟩ ⟨j,s,hs⟩ e
  have hg : B.graph (h.z i) t = B.graph (h.z j) s :=
    congrArg (fun x : Hits M => x.val.2) e
  have ti : t = s := congrFun hg i₁
  have he := B.separate ρ h.fit.leading
    ((h.fit.allowed (h.root i) (h.residue i) t).mpr ht)
    ((h.fit.allowed (h.root j) (h.residue j) s).mpr hs) hg
  have hd := congrArg ρ.hom he
  rw [h.residue,h.residue] at hd
  have hi : i = j := (by decide +kernel :
    ∀ b c, (label b:F) = label c → b = c) i j hd
  subst j
  subst s
  rfl

lemma ChartRoots.cover : Surjective h.code := by
  rintro ⟨x,h₀,hx⟩
  obtain ⟨z,t,ht,he⟩ := B.describe h.fit.root_units hx h₀
  obtain ⟨b,hb⟩ := h.fit.root_label ht.1
  have hz := h.fit.unique b ht.1 (h.root b) hb (h.residue b)
  rw [hz] at ht he
  exact ⟨⟨b,t,(h.fit.allowed (h.root b) (h.residue b) t).mp ht⟩,Subtype.ext he.symm⟩

lemma count_choices (n : ℕ) : Nat.card (Choices (atPrime n)) = 196*101^n := by
  have h₀ (b : Bool) : Nat.card {t : Coeff n // Keep b ((atPrime n).hom t)} = 98*101^n := by
    change Nat.card {t : Coeff n // Keep b (reduce n t)} = _
    rw [selected_card,good_count]
  rw [Nat.card_sigma,Fintype.sum_bool,h₀,h₀]
  ring

theorem count_lifts {N : M4 Twin.Zp} (D : Data N) (hd : Fits red true D) (n : ℕ) :
    Nat.card (Hits ((atLevel n).mapMatrix N)) = 196*101^n := by
  choose z hz hm using lift_roots D hd
  let t : ChartRoots (atPrime n) (D.map (atLevel n)) :=
    ⟨hd.change n,fun b => atLevel n (z b),fun b => image_root (hz b) n,
      fun b => (compatible n (z b)).trans (hm b)⟩
  have hbij : Bijective t.code := ⟨t.unique,t.cover⟩
  rw [← Nat.card_congr (Equiv.ofBijective _ hbij),count_choices]

end Gross.Layer
