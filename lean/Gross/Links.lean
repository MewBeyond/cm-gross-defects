import Gross.Submersion
import Gross.Avoidance

/-! Matched slopes and direction coordinates with a disjoint set of extra independent coordinates. -/

noncomputable section
namespace Gross.Spectrum

set_option autoImplicit false
open scoped Classical

open Finset Filter Metric
open scoped Topology

variable {X Y S T K F : Type} [Fintype X] [Fintype Y] [Fintype S] {p : S}

structure Links (p : S) where
  A : Finset S
  B : Finset S
  H : Finset S
  C : Finset S
  j : ↥H → S
  hj : Function.Injective j
  skip : ∀ i, j i ∉ A
  sub : H ⊆ B
  sub' : C ⊆ B
  apart : ∀ i ∈ C, i ∉ H
  anchor : p ∉ B

namespace Links
variable [Field F] (d : Links p)

section
variable [Field K] [Algebra F K]

def constrained (F : Type) [Field F] [Algebra F K] (a b : S → K) : Prop :=
  (∀ i ∈ d.A, a i ∈ known F ∅) ∧
  ∃ t ∈ known F (∅ : Set K), t ≠ 0 ∧
    ∀ i ∈ d.B, i ∉ d.C → b i - t * tag d.j a i ∈ known F ∅

def extra (b : S → K) (i : ↥d.C) : K := b i

end

variable [NontriviallyNormedField K] [CompleteSpace K] [Algebra F K] [Countable F]
    {f : (X → K) → Y → K} {a b : (X → K) → S → K} {x : X → K}

def fills {I : Type} (P : (I → K) → Prop) : Prop :=
  ∀ U : I → Set K, (∀ i, IsOpen (U i)) → (∀ i, (U i).Nonempty) →
    ∃ w, (∀ i, w i ∈ U i) ∧ P w

omit [Countable F] in
theorem prescribe (t : Tangent p f a b x T)
    {P : (↥d.C → K) → Prop} (hp : fills P) (hd : Dense (known F (∅ : Set K) : Set K))
    (hc : Fintype.card X = Fintype.card Y + (#d.A + #d.B))
    (hi : ∀ v, t.data v = 0 → (∀ i ∈ d.A, t.slope v i = 0) →
      (∀ i ∈ d.B, t.vec v i = 0) → v = 0)
    {V : Set (X → K)} (hV : V ∈ 𝓝 x) :
    ∃ y ∈ V, f y = f x ∧ d.constrained F (a y) (b y) ∧
      P (d.extra (b y)) := by
  obtain ⟨u,hu,hn,hm⟩ := t.shear hd hc hi d.j
  let g := fun v => mixed d.A d.B d.j u (f v) (a v) (b v)
  have hg : g '' V ∈ 𝓝 (g x) := by
    change map g (𝓝 x) = 𝓝 (g x) at hm
    rw [← hm]
    exact image_mem_map hV
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hg
  let U := fun i => ball (g x i) r
  have ho (i) : IsOpen (U i) := isOpen_ball
  have hn' (i) : (U i).Nonempty := ⟨_,mem_ball_self hr⟩
  choose z hz hz' using fun i => hd.exists_mem_open (ho i) (hn' i)
  let cc (i : ↥d.C) : Y ⊕ ↥d.A ⊕ ↥d.B := .inr (.inr ⟨i.val,d.sub' i.2⟩)
  obtain ⟨w,hw,hw'⟩ := hp (U ∘ cc) (fun i => ho _) (fun i => hn' _)
  let m : Y ⊕ ↥d.A ⊕ ↥d.B → K :=
    Sum.elim (f x) (Sum.elim (fun i => z (.inr (.inl i)))
      (fun i => if h : i.val ∈ d.C then w ⟨i.val,h⟩ else z (.inr (.inr i))))
  have hmem : m ∈ ball (g x) r := by
    rw [mem_ball,dist_pi_lt_iff hr]
    rintro (i|i|i)
    · simpa [m,g,mixed,part,offset] using hr
    · exact hz' (.inr (.inl i))
    · by_cases h : i.val ∈ d.C
      · simpa only [m,Sum.elim_inr,dif_pos h] using
          (show dist (w ⟨i.val,h⟩) (g x (.inr (.inr i))) < r from hw ⟨i.val,h⟩)
      · simpa only [m,Sum.elim_inr,dif_neg h] using
          (show dist (z (.inr (.inr i))) (g x (.inr (.inr i))) < r from hz' _)
  obtain ⟨y,hy,he⟩ := hs hmem
  refine ⟨y,hy,funext fun i => ?_,⟨?_,u,hu,hn,?_⟩,?_⟩
  · simpa [m,g,mixed,part,offset] using congrFun he (.inl i)
  · intro i hi
    have e : a y i = z (.inr (.inl ⟨i,hi⟩)) := by
      simpa [m,g,mixed,part,offset] using congrFun he (.inr (.inl ⟨i,hi⟩))
    rw [e]
    exact hz _
  · intro i hi hi'
    have e : b y i - u * tag d.j (a y) i = z (.inr (.inr ⟨i,hi⟩)) := by
      simpa [m,g,mixed,part,offset,hi'] using congrFun he (.inr (.inr ⟨i,hi⟩))
    rw [e]
    exact hz _
  · have he' : d.extra (b y) = w := by
      funext i
      simpa [m,g,mixed,part,offset,extra,cc,tag,i.2,d.apart i i.2] using congrFun he (cc i)
    rw [he']
    exact hw'

end Links

end Gross.Spectrum
