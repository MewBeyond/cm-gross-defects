import Gross.FactorPairs
import Gross.FactorIndex
import Gross.FactorWeights
import Gross.FactorBatches
import Gross.FactorSteps
import Gross.FactorMix
import Gross.FactorCriterion
import Gross.FactorResolvent
import Gross.FactorQuartic
import Gross.FactorFive
import Gross.FactorAll
import Gross.DiscSharp
import Gross.DiscData
import Gross.DiscStack
import Gross.DiscWedge
import Gross.DiscBasis
import Gross.DiscFrame
import Gross.DiscMap
import Gross.DiscLine
import Gross.DiscCert
import Gross.DiscZero
import Gross.DiscOne
import Gross.DiscPadic
import Gross.DiscPlane
import Gross.DiscZar
import Gross.DiscBad
import Gross.DiscLift
import Gross.DiscChart
import Gross.DiscGood
import Gross.ThinSlice
import Gross.ZarSlice
import Gross.TwoDescent
import Gross.TwoLengths
import Gross.Duo
import Gross.RamSizes
import Gross.RealControl
import Gross.RealGrowth
import Gross.Moving
import Gross.MovingFrob
import Gross.MovingDepth
import Gross.MovingLift
import Gross.CapCost
import Gross.CapImage
import Gross.RootPolynomial
import Gross.SupplyCost
import Gross.CapWitness
import Gross.CapInertia
import Gross.CapControl
import Gross.MinIntrinsic
import Gross.DescentLayers
import Gross.ChoiceLaw
import Gross.PlaceRegular
import Gross.Extremal
import Gross.Simultaneous
import Gross.Levels
import Gross.Certificates
import Gross.Chart
import Gross.Completion
import Gross.Coordinates
import Gross.Localization
import Gross.DecompositionLevels
import Gross.Fermat
import Gross.UnitRank
import Gross.Neutral
import Gross.Frontier
import Gross.Realize
import Gross.Minimal
import Gross.SquareClass
import Gross.Punctured
import Gross.FrameChecks
import Gross.OneSided
import Gross.DiagonalFiber
import Gross.Frozen
import Gross.LocalDegrees
import Gross.SmallInputs
import Gross.LayerPrimal
import Gross.LayerAction
import Gross.NormMinimum
import Gross.InertiaKernel
import Gross.EntrySpectrum
import Gross.ExpSigned
import Gross.TwinNoniso
import Gross.TwinLattice
import Gross.RealBox
import Gross.CheckedNine

/-!
Theorems of the article, at their precise formal interfaces. The letters
match the paper. The quoted prose includes the arithmetic interpretations
proved on paper. See the audit for the list of external inputs.
-/

noncomputable section
namespace Gross

open Module Submodule
open scoped Classical
set_option autoImplicit false


namespace Article

/-! ### A

For every number field, prime $p$ and integer $r\ge 1$, the $p$-adic closure of the locus of $\mathbb{Z}_p$-extensions with Gross defect at least $r$ consists of directions in $(r+1)$-dimensional character subspaces whose local images have dimension at most one. For $r=1$ this means wedge nullity at least two. If defect $r$ occurs, each integer $0\le m\le r-1$ occurs at a limit of directions of defect exactly $r$.
-/

theorem locus {K V I : Type} [NontriviallyNormedField K] [CompleteSpace K] [ProperSpace K]
    [NormedAddCommGroup V] [NormedSpace K V] [FiniteDimensional K V] [Fintype I]
    (L : I → V →ₗ[K] K × K) (hs : Separates L) (x : V) (hx : x ≠ 0) :
    finrank K (LinearMap.ker (localization L x)) = defect L x ∧
    (∀ r : ℕ, x ∈ closure {v | v ≠ 0 ∧ r ≤ defect L v} ↔ OnThin L x (r+1)) ∧
    (x ∈ closure (exceptional L) ↔ 2 ≤ finrank K (relaxed L x)) ∧
    ∀ m < defect L x, ∃ y ≠ 0, defect L y = m ∧
      y ∈ closure {v | v ≠ 0 ∧ defect L v = defect L x} :=
  ⟨quotient_formula L x hx,levels L hs x,closure_iff L x hx,all_levels hs hx⟩

theorem arbitrary_locus {K V I J : Type} [NontriviallyNormedField K]
    [CompleteSpace K] [ProperSpace K] [NormedAddCommGroup V]
    [NormedSpace K V] [FiniteDimensional K V] [Fintype I] [Fintype J]
    (L : I → V →ₗ[K] (J → K)) (hs : Separates L) (x : V) (hx : x ≠ 0) :
    decompositionRank L x = defect L x ∧
    finrank K (LinearMap.ker (localization L x)) = decompositionRank L x ∧
    (∀ r : ℕ, x ∈ closure {v | v ≠ 0 ∧ r ≤ decompositionRank L v} ↔
      ∃ U : Submodule K V, x ∈ U ∧ Thin L U ∧ finrank K U = r+1) ∧
    (x ∈ closure {v | v ≠ 0 ∧ 1 ≤ decompositionRank L v} ↔
      2 ≤ finrank K (relaxed (twoRows L) x)) ∧
    ∀ m < decompositionRank L x, ∃ y ≠ 0, decompositionRank L y = m ∧
      y ∈ closure {v | v ≠ 0 ∧ decompositionRank L v = decompositionRank L x} := by
  have h := decomposition_formula L x hx
  refine ⟨h,(quotient_formula L x hx).trans h.symm,decomposition_levels L hs x hx,?_,?_⟩
  · have he : {v | v ≠ 0 ∧ 1 ≤ decompositionRank L v} = exceptional (twoRows L) := by
      ext v
      apply and_congr_right
      intro hv
      rw [twoRows_fiber,decomposition_formula L v hv,size_fiber L hv]
      omega
    rw [he,closure_iff _ _ hx]
  · intro m hm
    obtain ⟨y,hy,he,hcl⟩ := all_levels hs hx m (by omega)
    refine ⟨y,hy,(decomposition_formula L y hy).trans he,closure_mono ?_ hcl⟩
    exact fun v hv => ⟨hv.1,(decomposition_formula L v hv.1).trans (hv.2.trans h.symm)⟩

/-! ### B

Let $K$ be CM of degree $2d$. For any prime $p$ the generic defect on each nonempty support of minus unit coordinates is $\max(0,h-1)$, where $h$ counts active places of $K^+$ that do not split in $K$. Now suppose $p$ splits completely in $K$. For each integer $k\ge 2$ with $d\ge 1+(k-1)2^k$, an anticyclotomic projective line has defect at least $k-1$ off a finite set. For every $d$, some direction of defect zero has wedge nullity at least $\lfloor(d-1)/2\rfloor$.
-/

/-- Arbitrary splitting. Inactive split rows are the family A.
X allows heterogeneous local blocks embedded in one ambient space.
U is a subspace supported at the single place p. -/
theorem generic_support {K I J E : Type} [NontriviallyNormedField K] [CompleteSpace K]
    [NormedAddCommGroup E] [NormedSpace K E] [FiniteDimensional K E] [Fintype I] [Fintype J]
    (T : Set I) (R B : (I → E) →ₗ[K] (I → K))
    (A : J → (I → E) →ₗ[K] K) (X U : Submodule K (I → E))
    (h2 : (2:K) ≠ 0) (hU : U ≤ X) {p : I}
    (hp : T = Set.univ ∨ p ∉ T) (h : Places.Pivot T R B A U p) :
    ∃ O : Set (I → E), IsOpen O ∧
      (∀ x ∈ X, (∀ i, x i ≠ 0) → x ∈ closure (O ∩ (X : Set (I → E)))) ∧
      ∀ y ∈ O ∩ (X : Set (I → E)), y ∈ X ∧ (∀ i, y i ≠ 0) ∧ (∀ j, A j y ≠ 0) ∧
        ∀ L : Submodule K (Places.LocalData I E), Places.Realizes T R B y L →
          finrank K L - 1 = (Fintype.card I - Fintype.card T) - 1 :=
  Places.regular_support T R B A X U h2 hU hp h

variable {K V I J : Type} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Fintype I] [Nonempty I]
  {L : I × Bool → V →ₗ[K] K × K} {U : (I → K) →ₗ[K] (J → K)}
  {B A : (I → K) →ₗ[K] (I → K)}

theorem families (D : Reciprocity L U B A) :
    (∀ k : ℕ, 2 ≤ k → (k-1)*2^k+1 ≤ Fintype.card I →
      Pencil (localPair A) k ∧ Pencil L k) ∧
    (∃ j : (I → K) →ₗ[K] V, Function.Injective j ∧
      (∀ x, j x = D.realizeMap (0,x)) ∧
      ∀ x, finrank K (fiber (localPair A) x) ≤ finrank K (fiber L (j x))) ∧
    (∃ y ≠ 0, defect L y = 0 ∧ (Fintype.card I-1)/2 ≤ finrank K (relaxed L y)) := by
  have hn : 0 < Fintype.card I := Fintype.card_pos
  refine ⟨fun k hk hd => ⟨family A k hk hd,D.family k hk hd⟩,?_,D.gap _ (by omega)⟩
  let j := D.realizeMap.comp (antiIn I K)
  have hi : Function.Injective j :=
    D.injective.comp fun _ _ he => congrArg Prod.snd he
  exact ⟨j,hi,fun _ => rfl,transport hi (fun x y h =>
    (D.mem_iff (0,x) (0,y)).mpr ((anti_iff A x y).mpr h))⟩

/-! ### C

In this split CM setting, assume plus unit rank $d-1$ and nonsingular minus regulator $R$. Every direction with nonzero cyclotomic component has defect zero. For a nonzero minus vector $x$, defect plus one is the nullity on its support of the principal block of $R$ minus the diagonal of local slopes, with the silent rows of $R$ appended on the same columns.
-/

theorem formula {R : Matrix I I K} (D : Reciprocity L U B R.mulVecLin)
    (hu : PlusRank U) (hi : Function.Injective R.mulVecLin) :
    Function.Bijective D.realizeMap ∧
    (∀ a : K, a ≠ 0 → ∀ x, defect L (D.realizeMap (a,x)) = 0) ∧
    ∀ x ≠ 0, defect L (D.realizeMap (0,x)) + 1 =
      finrank K (solution (block R x) (ratio R x)) := by
  refine ⟨⟨D.injective,D.surjective hu⟩,fun a ha x => ?_,fun x hx => ?_⟩
  · rw [D.defect_eq hu,mixed hi ha]
  · rw [D.defect_eq hu,support_formula R x hi hx]

/-! ### D

Still in the split CM setting, assume independent sign changes in the normal closure and the weak logarithm hypothesis of LG, Theorem 1.1. Then the plus unit rank is $d-1$ and $R$ is nonsingular. For a nonzero minus vector $x$ of support size $s$ with $z$ silent pairs and wedge nullity $w$, put $k=1+\delta(x)$ and $Q=k(k+z)+(w-z)(w-k)$. Then $w\ge\max(k,z)$ and $Q\le s$. Take as base the field of ordinary unit logarithms of the normal closure or its extension by the logarithms of all nonzero elements of $\mathbb{Q}_p$ of degree below $2d$ over $\mathbb{Q}$. The $d^2$ entries of $R$ are algebraically independent over this field. Fix the support, silent set, $k$ and $w$. In every nonempty relatively open set of such projective minus directions, the transcendence degrees of the slopes, the direction and their union range over exactly the integer triples $(a,b,c)$ with $Q\le a\le s$, $Q-k\le b\le s-1$ and $s+Q-k\le c\le a+b$. For $d\ge5$ the largest wedge nullity among all directions is $\lfloor(d-1)/2\rfloor$, attained at defect zero.
-/

omit [Nonempty I] in
theorem bounds {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    (log : Normalized p) (e : E →ₐ[ℚ] ℚ_[p])
    (O : SignedOrbit I (Multiples E) (rationalPrime p E))
    (H : WeakLogs log)
    {T : Type} [Fintype T] (a : T → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog log e ∘ a)) :
    let R := regulator log e O
    let F := unitField log e a
    Generic F R ∧ Function.Injective R.mulVecLin ∧ ∀ x ≠ 0, Profile F R x := by
  have g := relative_generic log e O H (kernel log e) a ha hi
  exact ⟨g,g.injective,fun x hx => profile g x hx⟩

omit [Nonempty I] in
theorem ranks {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    [DecidableEq I] (log : Normalized p) (e : E →ₐ[ℚ] ℚ_[p])
    (O : SignedOrbit I (Multiples E) (rationalPrime p E))
    (H : WeakLogs log)
    {T : Type} [Fintype T] (a : T → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog log e ∘ a))
    {U₀ : (I → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])}
    (D : RealRegulator (fieldLog log e ∘ a) U₀) (hn : ∀ s, U₀ (fun _ => s) = 0) :
    PlusRank U₀ ∧ Function.Injective (regulator log e O).mulVecLin :=
  ⟨plus_transfer log e H a hi D hn,(bounds log e O H a ha hi).2.1⟩

theorem global_bounds {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    [DecidableEq I] (log : Normalized p) (e : E →ₐ[ℚ] ℚ_[p])
    (O : SignedOrbit I (Multiples E) (rationalPrime p E))
    (H : WeakLogs log)
    {T : Type} [Fintype T] (a : T → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog log e ∘ a))
    {U₀ : (I → ℚ_[p]) →ₗ[ℚ_[p]] (J → ℚ_[p])}
    (D : RealRegulator (fieldLog log e ∘ a) U₀)
    {W : Type} [AddCommGroup W] [Module ℚ_[p] W] [FiniteDimensional ℚ_[p] W]
    {f : I × Bool → W →ₗ[ℚ_[p]] ℚ_[p] × ℚ_[p]}
    {b : (I → ℚ_[p]) →ₗ[ℚ_[p]] (I → ℚ_[p])}
    (C : Reciprocity f U₀ b (regulator log e O).mulVecLin) :
    let R := regulator log e O
    let F := unitField log e a
    PlusRank U₀ ∧ Generic F R ∧ Function.Injective R.mulVecLin ∧
      Function.Bijective C.realizeMap ∧
      (∀ x, defect f (C.realizeMap x) = defect (signed R.mulVecLin) x) ∧
      (∀ y : W, y ≠ 0 → (1 + defect f y)^2 ≤ Fintype.card I) ∧
      (∀ x ≠ 0, Profile F R x) ∧
      (∀ x, finrank ℚ_[p] (relaxed f (C.realizeMap x)) =
        finrank ℚ_[p] (relaxed (signed R.mulVecLin) x)) ∧
      (∀ x ≠ 0, TwoBounds F R x) ∧
      (5 ≤ Fintype.card I →
        let j := (Fintype.card I-1)/2
        (∀ y ≠ 0, finrank ℚ_[p] (relaxed f y) ≤ j) ∧
        ∃ y ≠ 0, defect f y = 0 ∧ finrank ℚ_[p] (relaxed f y) = j) := by
  obtain ⟨hu,hr⟩ := ranks log e O H a ha hi D C.unitNorm
  obtain ⟨hg,_,hx⟩ := bounds log e O H a ha hi
  refine ⟨hu,hg,hr,⟨C.injective,C.surjective hu⟩,C.defect_eq hu,?_,hx,C.weak_eq hu,
    two_bounds hg,exact_max C hu hg⟩
  intro y hy
  obtain ⟨⟨u,x⟩,rfl⟩ := C.surjective hu y
  rw [C.defect_eq hu,add_comm]
  by_cases h : u = 0
  · subst u
    exact square_bound hg x (fun he => hy (by rw [he]; exact map_zero C.realizeMap))
  rw [mixed hr h,Nat.zero_add,one_pow]
  exact Fintype.card_pos

omit [Nonempty I] in
theorem spectrum {p : ℕ} [Fact p.Prime] {E : Type} [Field E] [NumberField E]
    (log : Normalized p) (e : E →ₐ[ℚ] ℚ_[p])
    (O : SignedOrbit I (Multiples E) (rationalPrime p E))
    (H : WeakLogs log)
    {T : Type} [Fintype T] (a : T → Multiples E) (ha : ∀ j, O.neutral (a j))
    (hi : LinearIndependent ℚ (fieldLog log e ∘ a))
    (x : I → ℚ_[p]) (i : I) (hx : x i = 1) (α β γ : ℕ)
    (V : Set (I → ℚ_[p])) (hV : V ∈ nhds x) :
    let R := regulator log e O
    let F := unitField log e a
    Spectrum.permits R x α β γ ↔ Spectrum.occurs F R x i α β γ V := by
  haveI : Countable (unitField log e a) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    apply (IntermediateField.cardinalMk_adjoin_le ℚ (Set.range (fieldLog log e ∘ a))).trans
    exact sup_le (sup_le Cardinal.mk_le_aleph0 (Set.countable_range _).le_aleph0) le_rfl
  exact Spectrum.local_degrees (bounds log e O H a ha hi).1 hx V hV

omit [Nonempty I] in
theorem smaller {p : ℕ} [Fact p.Prime] [DecidableEq I]
    (log : Normalized p) (H : WeakLogs log) (R : Matrix I I ℚ_[p])
    (units : Set ℚ_[p]) (D : Degree.Presented log R units) :
    let F := Degree.base log (Fintype.card I) units
    Generic F R ∧ Function.Injective R.mulVecLin ∧
      (∀ x ≠ 0, TwoBounds F R x) ∧
      ∀ (x : I → ℚ_[p]) (i : I), x i = 1 →
        ∀ (α β γ : ℕ) (V : Set (I → ℚ_[p])), V ∈ nhds x →
          (Spectrum.permits R x α β γ ↔ Spectrum.occurs F R x i α β γ V) := by
  have hg := Degree.low_generic H D
  haveI := Degree.base_countable log (Fintype.card I) units
  refine ⟨hg,hg.injective,two_bounds hg,?_⟩
  intro x i h α β γ V hV
  exact Spectrum.local_degrees hg h V hV

/-! ### E

For the octic CM field defined by $X^8+9X^6+27X^4+31X^2+11$, every direction at $509$ has defect zero. At $1619$ the positive locus consists of two disjoint projective lines with four points removed from each. The defect there is one. Neither calculation uses LG.
-/

theorem chart_test (A : (Four → K) →ₗ[K] (Four → K))
    (hi : Function.Injective A) (D : Blocks (localPair A))
    (B : Binary K) (hB : D.transv.toLinearMap = B.linear) (hb : B.b ≠ 0)
    (a : K) (x : Four → K) (hx : (a,x) ≠ 0) :
    let u := (D.coord x).1
    let v := (D.coord x).2
    defect (signed A) (a,x) =
      if a = 0 ∧ ∃ z t : K, B.eqn z = 0 ∧ u.1 ≠ 0 ∧ u = u.1 • (1,z) ∧
        v = t • u ∧ Admissible (B.valAt z) t then 1 else 0 := by
  dsimp only
  rw [octic A hi D a x hx,hB,B.parametric hb]

open OcticData

theorem arithmetic_checks :
    Nat.Prime 509 ∧ Nat.Prime 1619 ∧
    certificate at509 = true ∧ at509.delta = 212 ∧
    certificate at1619 = true ∧ at1619.delta = 514 ∧
    (¬ ∃ w : ZMod 509, w^2 = 212) ∧
    (335:ZMod 1619)^2 = 514 ∧ (2*335:ZMod 1619) ≠ 0 :=
  ⟨prime509,prime1619,certificate509.1,certificate509.2,
    certificate1619.1,certificate1619.2,no_root509,root1619⟩

section Residue

open LocalSquare

local instance primeSmall : Fact (Nat.Prime 509) := ⟨prime509⟩
local instance primeLarge : Fact (Nat.Prime 1619) := ⟨prime1619⟩

theorem conclusion509
    (A : (Four → ℚ_[509]) →ₗ[ℚ_[509]] (Four → ℚ_[509]))
    (hi : Function.Injective A) (D : Blocks (localPair A))
    (T : Binary ℚ_[509]) (hT : D.transv.toLinearMap = T.linear)
    (ht : Matches T at509) (a : ℚ_[509]) (x : Four → ℚ_[509]) (hx : (a,x) ≠ 0) :
    defect (signed A) (a,x) = 0 := by
  obtain ⟨hb,hn⟩ := at_small ht
  rw [octic A hi D a x hx,hT]
  apply if_neg
  rintro ⟨_,h⟩
  obtain ⟨z,_,hz,_⟩ := (T.parametric hb _ _).mp h
  exact hn ⟨T.root z,(T.square_iff hb z).mpr hz⟩

theorem conclusion1619
    (A : (Four → ℚ_[1619]) →ₗ[ℚ_[1619]] (Four → ℚ_[1619]))
    (hi : Function.Injective A) (D : Blocks (localPair A))
    (T : Binary ℚ_[1619]) (hT : D.transv.toLinearMap = T.linear)
    (ht : Matches T at1619) : Lines.Classified A D T := by
  obtain ⟨hb,hd,hr⟩ := at_large ht
  exact Lines.split A hi D T hT hb hd hr

open Frame

theorem field509 {W : Type} [AddCommGroup W] [Module ℚ_[509] W]
    [FiniteDimensional ℚ_[509] W]
    {f : Four × Bool → W →ₗ[ℚ_[509]] ℚ_[509] × ℚ_[509]}
    {b : (Four → ℚ_[509]) →ₗ[ℚ_[509]] (Four → ℚ_[509])}
    {u : (Four → ℚ_[509]) →ₗ[ℚ_[509]] (Fin 3 → ℚ_[509])}
    (R : M4 ℤ_[509]) (h : PadicInt.toZMod.mapMatrix R = large 509 at509.R)
    (hu : UnitMatches at509 u) (C : Reciprocity f u b (atField R).mulVecLin) :
    ∀ w ≠ 0, defect f w = 0 := by
  have hp := plus_rank hu C.unitNorm unit509
  obtain ⟨hi,D,T,hT,ht⟩ := certified_chart R at509 frame509 h
  intro w hw
  obtain ⟨⟨a,x⟩,rfl⟩ := C.surjective hp w
  rw [C.defect_eq hp]
  exact conclusion509 _ hi D T hT ht _ _ (fun e => hw (by rw [e,map_zero]))

theorem field1619 {W : Type} [AddCommGroup W] [Module ℚ_[1619] W]
    [FiniteDimensional ℚ_[1619] W]
    {f : Four × Bool → W →ₗ[ℚ_[1619]] ℚ_[1619] × ℚ_[1619]}
    {b : (Four → ℚ_[1619]) →ₗ[ℚ_[1619]] (Four → ℚ_[1619])}
    {u : (Four → ℚ_[1619]) →ₗ[ℚ_[1619]] (Fin 3 → ℚ_[1619])}
    (R : M4 ℤ_[1619]) (h : PadicInt.toZMod.mapMatrix R = large 1619 at1619.R)
    (hu : UnitMatches at1619 u) (C : Reciprocity f u b (atField R).mulVecLin) :
    let A := (atField R).mulVecLin
    Function.Bijective C.realizeMap ∧
    (∀ v, defect f (C.realizeMap v) = defect (signed A) v) ∧
    ∃ (D : Blocks (localPair A)) (T : Binary ℚ_[1619]),
      D.transv.toLinearMap = T.linear ∧ Lines.Classified A D T := by
  have hp := plus_rank hu C.unitNorm unit1619
  obtain ⟨hi,D,T,hT,ht⟩ := certified_chart R at1619 frame1619 h
  exact ⟨⟨C.injective,C.surjective hp⟩,C.defect_eq hp,D,T,hT,conclusion1619 _ hi D T hT ht⟩

open Gross.Residue Gross.OcticField

theorem octic509 {W : Type} [AddCommGroup W] [Module ℚ_[509] W]
    [FiniteDimensional ℚ_[509] W]
    {f : Four × Bool → W →ₗ[ℚ_[509]] ℚ_[509] × ℚ_[509]}
    {b : (Four → ℚ_[509]) →ₗ[ℚ_[509]] (Four → ℚ_[509])}
    (log : Normalized 509)
    (C : Reciprocity f (plusMatrix checked509 log).mulVecLin b
      (minusMatrix checked509 log).mulVecLin) :
    ∀ w ≠ 0, defect f w = 0 := by
  rw [(matrices checked509 log).1,(matrices checked509 log).2] at C
  obtain ⟨hu,hi,D,T,hT,ht⟩ := from_roots log (by decide) checked509 inputs509 frame509
  have hp := plus_rank hu C.unitNorm unit509
  intro w hw
  obtain ⟨⟨a,x⟩,rfl⟩ := C.surjective hp w
  rw [C.defect_eq hp]
  exact conclusion509 _ hi D T hT ht _ _ (fun e => hw (by rw [e,map_zero]))

theorem octic1619 {W : Type} [AddCommGroup W] [Module ℚ_[1619] W]
    [FiniteDimensional ℚ_[1619] W]
    {f : Four × Bool → W →ₗ[ℚ_[1619]] ℚ_[1619] × ℚ_[1619]}
    {b : (Four → ℚ_[1619]) →ₗ[ℚ_[1619]] (Four → ℚ_[1619])}
    (log : Normalized 1619)
    (C : Reciprocity f (plusMatrix checked1619 log).mulVecLin b
      (minusMatrix checked1619 log).mulVecLin) :
    let A := (minusMatrix checked1619 log).mulVecLin
    Function.Bijective C.realizeMap ∧
    (∀ v, defect f (C.realizeMap v) = defect (signed A) v) ∧
    ∃ (D : Blocks (localPair A)) (T : Binary ℚ_[1619]),
      D.transv.toLinearMap = T.linear ∧ Lines.Classified A D T := by
  revert C
  rw [(matrices checked1619 log).1,(matrices checked1619 log).2]
  intro C
  obtain ⟨hu,hi,D,T,hT,ht⟩ := from_roots log (by decide) checked1619 inputs1619 frame1619
  have hp := plus_rank hu C.unitNorm unit1619
  exact ⟨⟨C.injective,C.surjective hp⟩,C.defect_eq hp,D,T,hT,conclusion1619 _ hi D T hT ht⟩

theorem characters509 {W : Type} [AddCommGroup W] [Module ℚ_[509] W]
    [FiniteDimensional ℚ_[509] W]
    {f : Label → W →ₗ[ℚ_[509]] ℚ_[509] × ℚ_[509]}
    (log : Normalized 509) (D : CharacterData checked509 log f) :
    ∀ w ≠ 0, defect f w = 0 :=
  octic509 log (reciprocity checked509 log inputs509 divisors509 unit509 (by decide) D)

theorem characters1619 {W : Type} [AddCommGroup W] [Module ℚ_[1619] W]
    [FiniteDimensional ℚ_[1619] W]
    {f : Label → W →ₗ[ℚ_[1619]] ℚ_[1619] × ℚ_[1619]}
    (log : Normalized 1619) (D : CharacterData checked1619 log f) :
    let A := (minusMatrix checked1619 log).mulVecLin
    ∃ e : (ℚ_[1619] × (Four → ℚ_[1619])) ≃ₗ[ℚ_[1619]] W,
      (∀ v, defect f (e v) = defect (signed A) v) ∧
      ∃ (B : Blocks (localPair A)) (T : Binary ℚ_[1619]),
        B.transv.toLinearMap = T.linear ∧ Lines.Classified A B T := by
  have C := reciprocity checked1619 log inputs1619 divisors1619 unit1619 (by decide) D
  obtain ⟨he,hv,hc⟩ := octic1619 log C
  exact ⟨LinearEquiv.ofBijective C.realizeMap he,hv,hc⟩

/-- The two full spaces of principal relations, with no arithmetic data
left as parameters. Their identification with global character spaces
is the class field theory step in the paper. -/
theorem principal509 :
    let L := LogLimit.normalized 509
    ∀ w ≠ 0, defect (restrictions checked509 L) w = 0 :=
  characters509 _ (character_data checked509 (LogLimit.normalized 509)
    separate509 inputs509 divisors509 double509)

theorem principal1619 :
    let L := LogLimit.normalized 1619
    let A := (minusMatrix checked1619 L).mulVecLin
    ∃ e : (ℚ_[1619] × (Four → ℚ_[1619])) ≃ₗ[ℚ_[1619]] space checked1619 L,
      (∀ v, defect (restrictions checked1619 L) (e v) = defect (signed A) v) ∧
      ∃ (B : Blocks (localPair A)) (T : Binary ℚ_[1619]),
        B.transv.toLinearMap = T.linear ∧ Lines.Classified A B T :=
  characters1619 _ (character_data checked1619 (LogLimit.normalized 1619)
    separate1619 inputs1619 divisors1619 double1619)


/-- Localization on the full tuple of continuous local functions that
annihilate the diagonal p-units. The applications use no supplied
character-space data. -/
theorem diagonal509 :
    ∀ w : diagonal checked509, w ≠ 0 →
      finrank ℚ_[509] (LinearMap.ker (localization (component checked509) w)) = 0 := by
  intro w hw
  obtain ⟨u,rfl⟩ := (localEquiv checked509 (LogLimit.normalized 509)).surjective w
  have hu : u ≠ 0 := fun e => hw (by rw [e,map_zero])
  exact (local_kernel _ _ u hu).trans (principal509 u hu)

theorem diagonal1619 :
    let L := LogLimit.normalized 1619
    let A := (minusMatrix checked1619 L).mulVecLin
    ∃ e : (ℚ_[1619] × (Four → ℚ_[1619])) ≃ₗ[ℚ_[1619]] diagonal checked1619,
      (∀ v ≠ 0, finrank ℚ_[1619] (LinearMap.ker (localization (component checked1619) (e v))) =
        defect (signed A) v) ∧
      ∃ (B : Blocks (localPair A)) (T : Binary ℚ_[1619]),
        B.transv.toLinearMap = T.linear ∧ Lines.Classified A B T := by
  obtain ⟨e,hv,hc⟩ := principal1619
  refine ⟨e.trans (localEquiv checked1619 (LogLimit.normalized 1619)),?_,hc⟩
  intro v h
  exact (local_kernel _ _ (e v) ((map_ne_zero_iff _ e.injective).mpr h)).trans (hv v)

end Residue

/-! ### F

For real matrices of order nine with the diagonal missing, two is a typical completion corank. Around the given example with entries in $\lbrace -1,0,1\rbrace$, every entrywise perturbation of the specified data by at most $1/20000$ has minimum completion rank seven.
-/

theorem real_box (t : RealNine.Off → ℝ)
    (h : ∀ k, |t k - RealNine.center k| ≤ 1/20000) :
    IsLeast (RealNine.ranks t) 7 :=
  RealNine.box_criterion RealNine.positive t h

theorem typical :
    ∃ U : Set (RealNine.Off → ℝ), IsOpen U ∧ U.Nonempty ∧
      ∀ t ∈ U, IsLeast (RealNine.ranks t) 7 :=
  RealNine.typical_of_box real_box

/-! ### G

The octic CM fields defined by $X^8+21X^6+150X^4+417X^2+388$ and $X^8+63X^6+483X^4+702X^2+97$ are arithmetically equivalent and their permutation modules on embeddings are isomorphic over $\mathbb{Z}[1/3]$. At the completely split prime $101$ the first has no positive Gross defect. In the second the positive locus consists of two disjoint projective lines with four points removed from each, all of defect one.
-/

section ArithmeticPair

open Twin
open scoped ComplexConjugate

theorem two_fields (s : Bool) :
    finrank ℚ (Twin.K s) = 8 ∧ Function.Bijective (Twin.emb s) ∧
    ∀ (σ : Twin.K s →ₐ[ℚ] ℂ) (x : Twin.K s), σ (Twin.bar s x) = conj (σ x) :=
  ⟨Twin.degree_eight s,Twin.all_embeddings s,Twin.complex_action s⟩

theorem different_fields : IsEmpty (Twin.K false ≃ₐ[ℚ] Twin.K true) :=
  Twin.nonisomorphic

theorem same_character (g : Twin.Auto) :
    (Twin.fixed g false).card = (Twin.fixed g true).card := Twin.equal_fixed g

theorem permutation_modules {R : Type*} [CommRing R] (h : IsUnit (3:R)) :
    ∃ e : (Twin.Tag → R) ≃ₗ[R] (Twin.Tag → R), ∀ (g : Twin.Auto) (x : Twin.Tag → R),
      e (x ∘ Twin.perm g true) = (e x) ∘ Twin.perm g false :=
  ⟨Twin.intertwiner h.unit h.unit_spec,Twin.equivariant h.unit h.unit_spec⟩

theorem diagonal_first :
    ∀ w : Twin.diagonal false, w ≠ 0 →
      finrank Twin.Qp (LinearMap.ker (localization (Twin.component false) w)) = 0 :=
  Twin.empty_side

theorem diagonal_second :
    let A := (Twin.R true (LogLimit.normalized 101)).mulVecLin
    ∃ e : Twin.Dir ≃ₗ[Twin.Qp] Twin.diagonal true,
      (∀ v ≠ 0, finrank Twin.Qp (LinearMap.ker
        (localization (Twin.component true) (e v))) = defect (signed A) v) ∧
      ∃ (B : Blocks (localPair A)) (T : Binary Twin.Qp),
        B.transv.toLinearMap = T.linear ∧ Lines.Classified A B T :=
  Twin.split_side

theorem positive_second :
    ∃ w : Twin.diagonal true, w ≠ 0 ∧
      finrank Twin.Qp (LinearMap.ker (localization (Twin.component true) w)) = 1 :=
  Twin.has_positive

end ArithmeticPair

/-! ### H

For the fields in G let $p=101$. In cyclic extensions of degree $p^r$, $r\ge1$, unramified away from $p$, take the $p$-part of the class group modulo primes above $p$. It always vanishes over the first field. Over the second its Galois coinvariants are cyclic of order at most $p^r$, attaining this order in exactly $196p^{r-1}$ extensions.
-/

section CyclicLayer

open Layer Frame
open scoped Twin

theorem local_equivalence {N : ℕ} [NeZero N] (M : M4 (ZMod N))
    (x y : Point (ZMod N)) :
    (∀ i s, LinearMap.ker (evaluate (place M i s x)) ≤
      LinearMap.ker (evaluate (place M i s y))) ↔ y ∈ localSpace M x :=
  Layer.local_kernels M x y

theorem finite_localization {N : ℕ} [NeZero N] (M : M4 (ZMod N)) (x : Point (ZMod N)) :
    Nonempty (CoinDual M x ≃ₗ[ZMod N] Dual (ZMod N) (Coin M x)) :=
  Layer.duality M x

theorem cyclic_first :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
      ∀ (n : ℕ) (x : Point (Coeff n)), Primitive x →
        Subsingleton (Coin (reduction M n) x) :=
  Layer.vanishing

theorem cyclic_second :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
      ∀ (n : ℕ), (∀ x : Point (Coeff n), Primitive x →
        IsAddCyclic (Coin (reduction M n) x) ∧
        Nat.card (Coin (reduction M n) x) ≤ 101^(n+1)) ∧
        Nat.card (Full (reduction M n)) = 196*101^n :=
  Layer.enumerated

theorem class_first :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
    ∀ (n : ℕ) (G : Type) [Group G] (g : G)
      (A : Set (Point (Coeff n)) → Type) [∀ S, AddCommGroup (A S)]
      [∀ S, DistribMulAction G (A S)] [∀ S, Finite (A S)],
      IsPGroup 101 G → Descent.Presented g A (reduction M n) →
        ∀ x : Point (Coeff n), Primitive x → Subsingleton (A (Layer.orbit x)) :=
  Descent.class_first

theorem class_second :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
    ∀ (n : ℕ) (G : Type) [Group G] (g : G)
      (A : Set (Point (Coeff n)) → Type) [∀ S, AddCommGroup (A S)]
      [∀ S, DistribMulAction G (A S)] [∀ S, Finite (A S)],
      IsPGroup 101 G → Descent.Presented g A (reduction M n) →
        (∀ x : Point (Coeff n), Primitive x →
          IsAddCyclic (classesOf (A (Layer.orbit x)) g) ∧
          Nat.card (classesOf (A (Layer.orbit x)) g) ≤ 101^(n+1) ∧
          ∃ a : A (Layer.orbit x), AddSubgroup.closure (MulAction.orbit G a) = ⊤) ∧
        Nat.card (Descent.Top g A) = 196*101^n :=
  Descent.class_second

end CyclicLayer

/-! ### I

For the fields in G let $p=101$. Among finite abelian $p$-extensions unramified away from $p$, the least degrees for failure of the Hasse norm principle are $p^4$ and $p^2$, attained by exactly one and two extensions, respectively.
-/

section NormGroup

open Layer Frame
open scoped Twin

theorem norm_descent {R : Type} [CommRing R] (M : M4 R) (N : Submodule R (Point R)) :
    Nonempty (↥(Norm.obstruction M N) ≃ₗ[R] ↥(Norm.onGroup M N)) :=
  Norm.descent M N

theorem norm_first :
    ∃ M : M4 Twin.Zp, atField M = Twin.R false (LogLimit.normalized 101) ∧
      ∀ n, Norm.least (reduction M n) (101^4) 1 :=
  Norm.minimum_first

theorem norm_second :
    ∃ M : M4 Twin.Zp, atField M = Twin.R true (LogLimit.normalized 101) ∧
      ∀ n, Norm.least (reduction M n) (101^2) 2 :=
  Norm.minimum_second

end NormGroup

/-! ### J

For the fields in G let $p=101$ and $r\ge1$. Among $(\mathbb{Z}/p^r\mathbb{Z})^3$-extensions unramified away from $p$ containing the cyclotomic layer of degree $p^r$, the ordinary $p$-class group has minimum order $p^{3r}$. It is then $(\mathbb{Z}/p^r\mathbb{Z})^3$. The numbers attaining this minimum are $p^{4(r-1)}$ times $p(p+1)(p^2+1)$ and $p(p-1)(p^2-1)$, respectively.
-/

section OrdinaryLayers

open Frame Layer
open scoped Twin

theorem good_planes (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ D : Data M, ∀ n, Nat.card (Triple.Planes (D.map (atLevel n))) =
        (if s then 101*100*(101^2-1) else 101*102*(101^2+1)) * 101^(4*n) :=
  Triple.arithmetic s

theorem one_commutator {R : Type} [CommRing R] {M : M4 R} (B : Data M)
    (x y : Vec R) (h : Triple.test B x y) (P : Norm.Coords R) :
    Norm.test M P ∧ Norm.applyForm P (0,x) (0,y) = 0 ↔
    ∃ c : R, P = c • Norm.pencil B (-(Triple.pair B 0 1 x y)) (Triple.pair B 1 0 x y) :=
  Triple.single_generator B x y h P

theorem local_lifting {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
    {M : M4 R} (B : Data M)
    (β : Point R →ₗ[R] Point R →ₗ[R] V) (φ : Point R →ₗ[R] V →ₗ[R] R)
    (h : Triple.valid β φ) (u d : R) (hu : 2*u = 1) (hd : 3*d = u^2)
    (bp bq : Four → V) (hp : φ (1,0) = 0)
    (hb : ∀ i s, β (Norm.inertia i s) (Norm.other M i s) = 0) :
    ∃ c, ∀ i s, Triple.lifts (Triple.law β φ h u d hu hd c)
      (Norm.inertia i s) (Norm.other M i s) (bp i) (bq i) :=
  Triple.odd_correction B β φ h u d hu hd bp bq hp hb

theorem third_weight {R Y : Type} [CommRing R] [AddCommGroup Y] [Module R Y]
    (H : Set (Triple.Ambient R)) :
    Nonempty ({φ : Triple.Ambient R →ₗ[R] (R × R) →ₗ[R] Y //
        Triple.jac φ ∧ ∀ x ∈ H, φ x = 0} ≃
      {f : (R × R) →ₗ[R] Y // ∀ x ∈ H, f x.2.1 = 0} ×
      {g : (R × R) →ₗ[R] Y // ∀ x ∈ H, g x.2.2 = 0}) :=
  ⟨Triple.thirdEquiv H⟩

theorem model_minimum (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ B : Data M, ∀ (n : ℕ),
        let A := Minimum.Intrinsic (B.map (atLevel n))
        IsLeast (Minimum.sizes A) (101^(3*(n+1))) ∧
        (∀ S, Minimum.LayerSet S → Nat.card (A S) = 101^(3*(n+1)) →
          Nonempty (A S ≃+ Minimum.Cube (Coeff n))) ∧
        Nat.card (Minimum.Attaining A) =
          (if s then 101*100*(101^2-1) else 101*102*(101^2+1)) * 101^(4*n) :=
  Minimum.intrinsic s

theorem ordinary_minimum (s : Bool) :
    ∃ M : M4 Twin.Zp, atField M = Twin.R s (LogLimit.normalized 101) ∧
      ∃ B : Data M, ∀ (n : ℕ) (A : Set (Vec (Coeff n)) → Type)
          [∀ H, AddCommGroup (A H)] [∀ H, Finite (A H)],
        Minimum.Models (B.map (atLevel n)) A →
        IsLeast (Minimum.sizes A) (101^(3*(n+1))) ∧
        (∀ S, Minimum.LayerSet S → Nat.card (A S) = 101^(3*(n+1)) →
          Nonempty (A S ≃+ Minimum.Cube (Coeff n))) ∧
        Nat.card (Minimum.Attaining A) =
          (if s then 101*100*(101^2-1) else 101*102*(101^2+1)) * 101^(4*n) :=
  Minimum.ordinary s

end OrdinaryLayers

end Article
end Gross
