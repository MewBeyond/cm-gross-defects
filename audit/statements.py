"""Regression checks on the formal statement side of the correspondence.

The entries below are taken from the Lean type and foundation transcript,
not the prose annotations. For named predicates also check defining clauses
in the source. These checks complement the kernel run and the mathematical
interpretation in AUDIT.md.
"""
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

LEAN = Path(__file__).resolve().parents[1]/"lean"


def compact(s):
    return "".join(s.replace("Gross.", "").replace("↥", "").replace("⇑", "").split())


def need(text, *parts):
    s = compact(text)
    for phrase in parts:
        assert compact(phrase) in s, phrase


def source(name, *parts):
    raw = (LEAN/"Gross"/(name+".lean")).read_text("utf8")
    need(re.sub(r"/-.*?-/|--[^\n]*", "", raw, flags=re.S), *parts)


def binder(name, *parts):
    """Lean can omit types of existential witnesses in pretty output."""
    raw = (LEAN/"Article.lean").read_text("utf8")
    raw = re.sub(r"/-.*?-/|--[^\n]*", "", raw, flags=re.S)
    start = re.search(r"^theorem "+name+r"\b", raw, re.M)
    assert start is not None
    need(re.split(r"\n(?:theorem|end|section)\b", raw[start.end():], 1)[0], *parts)


def check(log):
    items = {}
    for m in re.finditer(r"^Gross\.Article\.(\w+)\b(.*?)\n'Gross\.Article\.\1' "
                         r"(?:depends on axioms: \[(.*?)\]|does not depend on any axioms)$",
                         log, flags=re.M | re.S):
        name, signature, deps = m.groups()
        assert name not in items
        if deps:
            assert set(deps.split(", ")) <= {"propext", "Classical.choice", "Quot.sound"}
        items[name] = compact(signature)
    names = re.findall(r"^#check Gross\.Article\.(\w+)$", (LEAN/"Check.lean").read_text("utf8"), re.M)
    assert list(items) == names
    assert [k for k, v in items.items() if "WeakLogs" in v] == ["bounds", "ranks", "global_bounds", "spectrum", "smaller"]

    need(items["locus"], "[ProperSpace K]", "(hs : Separates L)", "(hx : x ≠ 0)",
         "LinearMap.ker (localization L x)", "r ≤ defect L v} ↔ OnThin L x (r+1)",
         "closure (exceptional L) ↔ 2 ≤ Module.finrank K (relaxed L x)",
         "∀ m < defect L x", "y ≠ 0 ∧ defect L y = m",
         "y ∈ closure {v | v ≠ 0 ∧ defect L v = defect L x}")
    need(items["arbitrary_locus"], "(hs : Separates L)", "(hx : x ≠ 0)",
         "decompositionRank L x = defect L x", "r ≤ decompositionRank L v",
         "x ∈ U ∧ Thin L U ∧ Module.finrank K U = r+1", "relaxed (twoRows L) x",
         "∀ m < decompositionRank L x")
    source("Decomposition", "LinearMap.range (L i).dualMap", "(K ∙ x).dualAnnihilator",
           "⨆ i, perpendicular (K := K) x ⊓ decomposition L i")
    source("Wedge", "x ∈ U ∧ Thin L U ∧ k ≤ finrank K U")
    source("Local", "∃ a : K, y = a • x", "∀ i, Along K (L i x) (L i y)")
    need(items["generic_support"], "Places.Pivot T R B A U p", "T = Set.univ ∨ p ∉ T",
         "IsOpen O", "(h2 : 2 ≠ 0) (hU : U ≤ X)",
         "∀ x ∈ X, (∀ (i : I), x i ≠ 0) → x ∈ closure (O ∩ ↑X)",
         "∀ y ∈ O ∩ ↑X", "∀ (i : I), y i ≠ 0", "∀ (j : J), (A j) y ≠ 0", "Places.Realizes T R B y L",
         "Module.finrank K L - 1 = Fintype.card I - Fintype.card ↑T - 1")
    source("PlaceStar", "∀ i ∈ T, ∃ x ∈ U, R x i ≠ 0",
           "p ∈ T → ∃ x ∈ U, B x p ≠ R x p", "∀ w ∈ U, ∀ i ≠ p, w i = 0")
    source("PlaceSpans", "Along K (x i,R x i) ((y i,R y i)+(u i,B u i))",
           "Along K (x i,R x i) ((y i,R y i)-(u i,B u i))",
           "∀ i ∉ T, Along K (x i) (y i) ∧ u i = 0")
    source("PlaceSize", "(∀ y u, (y,u) ∈ L → Allowed T R B x y u)",
           "(∀ y, Allowed T R B x y 0 → (y,0) ∈ L)")
    need(items["families"], "(D : Reciprocity L U B A)", "2 ≤ k → (k-1)*2^k+1 ≤ Fintype.card I",
         "Pencil (localPair A) k ∧ Pencil L k", "j x = D.realizeMap (0,x)",
         "defect L y = 0 ∧ (Fintype.card I-1)/2 ≤ Module.finrank K (relaxed L y)")
    assert "PlusRank" not in items["families"]
    source("Pencil", "¬ Along K x y", "{a : K | finrank K (fiber L (x + a • y)) < k}.Finite")
    source("Characters", "U (total c) = 0 ∧ B (total c) = vtotal c ∧ A (diff c) = vdiff c",
           "∀ s, U s = 0 → ∃ a, ∀ i, s i = a")
    need(items["formula"], "(hu : PlusRank U)", "(hi : Function.Injective R.mulVecLin)",
         "a ≠ 0 → ∀ (x : I → K), defect L (D.realizeMap (a,x)) = 0",
         "x ≠ 0 → defect L (D.realizeMap (0,x)) + 1 =",
         "Module.finrank K (solution (block R x) (ratio R x))")
    source("Support", "Matrix (Active x ⊕ Silent R.mulVecLin x) (Active x) K",
           "R.mulVecLin x i / x i", "LinearMap.ker (B.mulVecLin - target d)")

    need(items["global_bounds"], "(O : SignedOrbit", "(H : WeakLogs log)", "(D : RealRegulator",
         "(C : Reciprocity", "unitField log e a", "PlusRank U₀ ∧ Generic (F) R",
         "Function.Injective R.mulVecLin", "(1+defect f y)^2 ≤ Fintype.card I",
         "x ≠ 0 → TwoBounds (F) R x", "5 ≤ Fintype.card I →",
         "j := (Fintype.card I-1)/2", "Module.finrank ℚ_[p] (relaxed f y) ≤ j",
         "defect f y = 0 ∧ Module.finrank ℚ_[p] (relaxed f y) = j")
    need(items["spectrum"], "(H : WeakLogs log)", "(hx : x i = 1)", "(hV : V ∈",
         "unitField log e a", "Spectrum.permits R x α β γ", "Spectrum.occurs (F) R x i α β γ V")
    need(items["smaller"], "(H : WeakLogs log)", "(D : Degree.Presented log R units)",
         "Degree.base log (Fintype.card I) units","Generic (F) R", "Function.Injective R.mulVecLin",
         "x ≠ 0 → TwoBounds (F) R x", "Spectrum.permits R x α β γ",
         "Spectrum.occurs (F) R x i α β γ V")
    source("SmallInputs", "x ≠ 0 ∧ IsAlgebraic ℚ x ∧ (x ∈ B ∨ (minpoly ℚ x).natDegree < 2*d)",
           "v g (a q) = action.ρ g q.2 q.1", "v (g⁻¹*t) (b j) = v (h⁻¹*t) (b j)",
           "Nonempty (Record L R B u)")
    source("LocalDegrees", "∃ y ∈ V, y p = 1 ∧ same R x y",
           "defect (signed R.mulVecLin) (0,y) = defect (signed R.mulVecLin) (0,x)",
           "finrank ℚ_[l] (relaxed (signed R.mulVecLin) (0,y)) =",
           "ExactCost F (ratio R y) α ∧ ExactCost F (keep y y) β",
           "ExactCost F (Sum.elim (ratio R y) (keep y y)) γ",
           "allowed (Fintype.card (Active x)) k (k*(k+z)+(w-z)*(w-k)) α β γ")
    source("Neighborhood", "q ≤ α ∧ α ≤ s ∧ q-k ≤ β ∧ β < s ∧ s+(q-k) ≤ γ ∧ γ ≤ α+β")
    source("Padic", "(∀ j, a j ≠ 0) → (∀ j, IsAlgebraic ℚ (a j)) →",
           "LinearIndependent ℚ (L.value ∘ a) → AlgebraicIndependent ℚ (L.value ∘ a)")
    source("DualBounds", "let q := k*(k+z) + (w-z)*(w-k)", "k ≤ w ∧ z ≤ w ∧ q ≤ s",
           "Costs F (ratio R x) q", "∀ a : K, a ≠ 0 → Costs F (a • keep x x) (q-k)",
           "Costs F (Sum.elim (ratio R x) (a • keep x x)) (s+(q-k))")

    for p in (509, 1619):
        signature = items["diagonal"+str(p)]
        need(signature, "LinearMap.ker",
             "localization (OcticField.component Residue.checked"+str(p), "≠ 0 →")
        assert not any(word in signature for word in ("CharacterData", "Reciprocity", "Fact", "PlusRank"))
    need(items["diagonal509"], "OcticField.diagonal Residue.checked509")
    binder("diagonal1619", "∃ e : (ℚ_[1619] × (Four → ℚ_[1619])) ≃ₗ[ℚ_[1619]] diagonal checked1619,")
    assert items["diagonal509"].endswith("=0")
    need(items["diagonal1619"], "∃ e", "defect (signed A) v", "Lines.Classified A B T")
    source("Diagonal", "∀ i, Local.Character (f i)", "Away p x → ∑ i, f i (embedding h i x) = 0")
    source("Punctured", "{none,some 0,some (-1),some (-l⁻¹)}", "∃ z w : K, z ≠ w",
           "(deleted (T.valAt z)).card = 4", "(deleted (T.valAt w)).card = 4",
           "lies z v → lies w v → v = 0", "part T w (D.coord x)) then 1 else 0")
    need(items["real_box"], "t : RealNine.Off → ℝ", "∀ (k : RealNine.Off), |t k - RealNine.center k| ≤ 1 / 20000",
         "IsLeast (RealNine.ranks t) 7")
    binder("typical", "∃ U : Set (RealNine.Off → ℝ),")
    need(items["typical"], "∃ U,", "IsOpen U ∧ U.Nonempty",
         "∀ t ∈ U, IsLeast (RealNine.ranks t) 7")
    source("RealBox", "{ij : Pos × Pos // ij.1 ≠ ij.2}", "A k.val.1 k.val.2",
           "supplied (realTable sample)", "∃ A : Nine, supplied A = t ∧ A.rank = r")
    source("RowTest", "∀ i j : Pos, |entry (sample i) j| ≤ 1 ∧ (i = j → entry (sample i) j = 0)")
    source("CheckedNine", "positive : validates sample polynomials squares multipliers")
    need(items["two_fields"], "Module.finrank ℚ (Twin.K s) = 8", "Function.Bijective (Twin.emb s)",
         "σ ((Twin.bar s) x) = (starRingEnd ℂ) (σ x)")
    need(items["different_fields"], "IsEmpty (Twin.K false ≃ₐ[ℚ] Twin.K true)")
    need(items["same_character"], "(g : Twin.Auto)", "(Twin.fixed g false).card = (Twin.fixed g true).card")
    binder("permutation_modules", "(h : IsUnit (3:R))", "∃ e : (Twin.Tag → R) ≃ₗ[R] (Twin.Tag → R)")
    need(items["permutation_modules"], "[CommRing R] (h : IsUnit 3)", "Twin.Tag → R",
         "e (x ∘ Twin.perm g true) = e x ∘ Twin.perm g false")
    need(items["diagonal_first"], "Twin.diagonal false", "LinearMap.ker",
         "localization (Twin.component false)", "≠ 0 →")
    assert items["diagonal_first"].endswith("=0")
    binder("diagonal_second", "∃ e : Twin.Dir ≃ₗ[Twin.Qp] Twin.diagonal true,")
    binder("positive_second", "∃ w : Twin.diagonal true,")
    need(items["diagonal_second"], "Twin.R true (LogLimit.normalized 101)", "∀ (v : Twin.Dir)",
         "localization (Twin.component true)", "defect (signed A) v", "Lines.Classified A B T")
    need(items["positive_second"], "∃ w, w ≠ 0 ∧", "localization (Twin.component true)")
    assert items["positive_second"].endswith("=1")
    source("TwinField", "if b then X^8+C 63*X^6+C 483*X^4+C 702*X^2+C 97",
           "else X^8+C 21*X^6+C 150*X^4+C 417*X^2+C 388", "AdjoinRoot (rational b)",
           "rational : ℚ[X] := (g b).map (Int.castRingHom ℚ)")
    source("TwinAction", "N.val.comp (g.toAlgHom.comp (liftEmb s j))",
           "emb s (perm g s j) = acted g s j")
    source("TwinEquivalence", "Finset.univ.filter (fun j => acted g s j = emb s j)")
    source("TwinDiagonal", "∀ i, Local.Character (f i)", "PUnit s x → ∑ i, f i (emb s i x) = 0")

    need(items["local_equivalence"], "[NeZero N]", "Layer.Point (ZMod N)",
         "Layer.evaluate ((Layer.place M i s) x)", "Layer.evaluate ((Layer.place M i s) y)",
         "↔ y ∈ Layer.localSpace M x")
    need(items["finite_localization"], "[NeZero N]", "Layer.CoinDual M x", "Layer.Coin M x")
    for side, tag in (("first", "false"), ("second", "true")):
        t = items["cyclic_"+side]
        need(t, "Twin.R "+tag+" (LogLimit.normalized 101)", "Layer.Primitive x →",
             "Layer.Coin (Layer.reduction M n) x")
        assert all(k not in t for k in ("Fact", "WeakLogs", "Reciprocity", "Schanuel"))
    need(items["cyclic_first"], "Subsingleton (Layer.Coin (Layer.reduction M n) x)")
    need(items["cyclic_second"], "IsAddCyclic (Layer.Coin (Layer.reduction M n) x)",
         "Nat.card (Layer.Coin (Layer.reduction M n) x) ≤ 101^(n+1)",
         "Nat.card (Layer.Full (Layer.reduction M n)) = 196*101^n")
    source("LayerLocal", "IsUnit x.1 ∨ ∃ i, IsUnit (x.2 i)", "if s then u+v else u-v",
           "∀ i s, ∃ c : R, place M i s y = c • place M i s x")
    source("LayerGroups", "LinearMap.ker (Dual.eval R (Point R) x)",
           "LinearMap.range (place M i s).dualMap", "⨆ i, ⨆ s, globalKernel x ⊓ localImages M i s",
           "kernelQuotient (R := R) (V := ↥(globalKernel x)) (norms M x)")
    source("LayerTower", "Coeff (n : ℕ) := ZMod (101^(n+1))", "toZModPow (n+1)")
    source("LayerArithmetic", "(atLevel n).mapMatrix M", "∃ c : R, IsUnit c ∧ y = c • x")
    source("LayerPrimal", "∃ x, Primitive x ∧ Nat.card (Coin M x) = N ∧ S = orbit x")
    need(items["norm_descent"], "Submodule R (Layer.Point R)", "Norm.obstruction M N",
         "≃ₗ[R]", "Norm.onGroup M N")
    for side, tag, power, n in (("first", "false", 4, 1), ("second", "true", 2, 2)):
        s = items["norm_"+side]
        need(s, "Twin.R "+tag+" (LogLimit.normalized 101)",
             f"Norm.least (Layer.reduction M n) (101^{power}) {n}")
        assert all(k not in s for k in ("Fact", "WeakLogs", "Reciprocity", "Schanuel"))
    source("NormDescent", "laws f ∧ ∀ i s, f (N.mkQ (inertia i s)) (N.mkQ (other M i s)) = 0")
    source("NormForms", "test M P ∧ ∀ w ∈ N, ∀ v, applyForm P v w = 0")
    source("NormFirstLayer", "1 < Nat.card (onGroup M L)")
    source("NormCuts", "N.toAddSubgroup.index")
    source("NormMinimum", "fails M N ∧ fieldDegree N = d", "∀ N, fails M N → degree ≤ fieldDegree N",
           "Nat.card (AtDegree M degree) = howMany")
    need(items["good_planes"], "Twin.R s (LogLimit.normalized 101)", "Nat.card (Triple.Planes",
         "Layer.atLevel n", "101 * 100 * (101^2-1)", "101 * 102 * (101^2+1)", "101^(4*n)")
    need(items["one_commutator"], "Triple.test B x y", "Norm.test M P",
         "Norm.applyForm P (0,x) (0,y) = 0", "Norm.pencil B", "Triple.pair B 0 1 x y")
    need(items["local_lifting"], "Triple.valid β φ", "2*u = 1", "3*d = u^2",
         "(β (Norm.inertia i s)) (Norm.other M i s) = 0", "Triple.lifts")
    need(items["third_weight"], "Triple.jac φ", "∀ x ∈ H, φ x = 0",
         "∀ x ∈ H, f x.2.1 = 0", "∀ x ∈ H, g x.2.2 = 0")
    source("TripleBases", "Set.range (mix x y)", "∃ x y, test B x y ∧ S = rowSpan x y")
    source("TriplePair", "let a := pair B 1 0 x y", "let b := pair B 0 1 x y",
           "IsUnit (pf (-b) a (B.tail (-b) a))")
    source("TripleOdd", "φ x (β y z) - φ y (β x z) + φ z (β x y) = 0",
           "law β φ h u d hu hd c")
    source("TripleJacobi", "area x.2.1 y.2.1,area x.2.2 y.2.2",
           "ψ x (areas y z) - ψ y (areas x z) + ψ z (areas x y) = 0")
    for side, tag in (("first", "false"), ("second", "true")):
        need(items["class_"+side], "Twin.R "+tag+" (LogLimit.normalized 101)",
             "IsPGroup 101 G", "Descent.Presented g A (Layer.reduction M n)", "Layer.Primitive x")
    need(items["class_first"], "Subsingleton (A (Layer.orbit x))")
    need(items["class_second"], "IsAddCyclic (Layer.classesOf (A (Layer.orbit x)) g)",
         "Nat.card (Layer.classesOf (A (Layer.orbit x)) g) ≤ 101^(n+1)",
         "AddSubgroup.closure (MulAction.orbit G a) = ⊤",
         "Nat.card (Descent.Top g A) = 196*101^n")
    source("DescentCommutator", "∀ z, ∃ (a : A) (n : ℕ), z = ι a * s^n",
           "∀ x, s * ι x = ι (g • x) * s", "j x = 0 ↔ ι x ∈ commutator P")
    source("DescentImage", "FromCyclic g j", "u.ker = (sums M x).toAddSubgroup",
           "∀ w, (∃ a, j a = w) ↔ ∃ v : globalKernel x, u v.val = w")
    source("DescentLayers", "Realizes M x g (A (Layer.orbit x))",
           "Nat.card (classesOf (A S) g) = 101^(n+1) ∧ S = Layer.orbit x")
    need(items["ordinary_minimum"], "Twin.R s (LogLimit.normalized 101)",
         "Minimum.Models", "Layer.atLevel n", "IsLeast (Minimum.sizes A) (101^(3*(n+1)))",
         "Minimum.LayerSet S", "Nonempty (A S ≃+ Minimum.Cube (Layer.Coeff n))",
         "Nat.card (Minimum.Attaining A)", "101 * 100 * (101^2-1)", "101 * 102 * (101^2+1)", "101^(4*n)")
    source("MinQuotient", "(R × R) × R", "((R × R) × Second (value B x y)) × Third B x y")
    source("MinClass", "∃ q : A →+ Model B x y, Surjective q",
           "Nat.card (core B q) = 101^m", "IsPGroup 101 G", "q c.val = 0 ↔ c ∈ aug G (core B q)")
    source("MinPlanes", "∃ x y, Injective (mix x y) ∧ S = rowSpan x y",
           "∀ x y, Injective (mix x y) → Comparison B x y (A (rowSpan x y))",
           "LayerSet S ∧ Nat.card (A S) = 101^(3*(n+1))")
    need(items["model_minimum"], "Twin.R s (LogLimit.normalized 101)",
         "Minimum.Intrinsic", "Layer.atLevel n", "IsLeast (Minimum.sizes A) (101^(3*(n+1)))",
         "Minimum.LayerSet S", "Nonempty (A S ≃+ Minimum.Cube (Layer.Coeff n))",
         "Nat.card (Minimum.Attaining A)", "101 * 100 * (101^2-1)", "101 * 102 * (101^2+1)", "101^(4*n)")
    assert all(k not in items["model_minimum"] for k in ("Minimum.Models", "WeakLogs", "Schanuel", "Fact"))
    source("MinCanonical", "r = value B a b", "r = purePair (value B a b) u", "r = cyclic B u v w",
           "(Submodule.span R S)", "(R × R) ⧸ twoRelations B S", "Double R ⧸ threeRelations B S")
    print("Lean type transcript and defining clauses checked for A through J", len(items), "entries")

    def signature(name):
        label = "Gross."+name
        part = log.split("\n'"+label+"' ", 1)
        assert len(part) == 2, label
        body = part[0].rsplit("\n"+label+" ", 1)
        assert len(body) == 2, label
        return body[1]

    need(signature("Choice.dual_test"), "Choice.feasible π k ↔", "∃ Y, Choice.ProperRows π Y",
         "Module.finrank K Y = Module.finrank K G + k - Fintype.card I")
    need(signature("Choice.criterion_five"), "5 ≤ ∑ j, e j", "Function.Injective (Choice.col π i)",
         "Choice.feasible π 2 ↔ 2 ≤ Fintype.card I ∧ ∀ i ∈ D, e i + 2 ≤ ∑ j, e j")
    source("ChoiceDual", "U ≤ LinearMap.ker π ∧ Lines U ∧ finrank K U = k")
    print("Block duality and the five-degree decision criterion checked")

    need(signature("Spectrum.entry_spectrum"), "AlgebraicIndependent F (CrossBlock.entries B C)",
         "Spectrum.allowed", "Spectrum.Entries.Table", "Sum.elim", "Subfield K")
    need(signature("Spectrum.matrix_points"), "Spectrum.allowed",
         "ExactCost F", "known F (Set.range (CrossBlock.entries B C))")
    source("EntryCost", r"∀ I : Finset P, ExactCost F (supplied x p I) (γ + #(I \ M))")
    need(signature("BCH.associative"), "BCH.compose L (BCH.compose L u v) w",
         "BCH.compose L u (BCH.compose L v w)")
    need(signature("BCH.iterated"), "BCH.bracket L t (BCH.bracket L u v)", "(L.φ t.x) ((L.β u.x) v.x)")
    need(signature("Triple.redundant"), "Triple.jac ψ", "ψ y = 0", "ψ z = 0", "(ψ x) (Triple.areas y z) = 0")
    need(signature("Triple.inertia_all"), "Twin.R s (LogLimit.normalized 101)",
         "Surjective", "Triple.detect", "Norm.inertia i b", "Layer.atLevel n")
    need(signature("Inertia.decomposition"), "IsUnit 2", "b i ≤ a i",
         "b i ≤ m", "b i = m", "Inertia.paired", "Inertia.Out m a")
    need(signature("Layer.detect_zero"), "IsPGroup p G", "Subsingleton", "Layer.classesOf A g")
    print("Entry lists, class-three operations, third weights and finite actions checked")

    need(signature("Exponential.Schanuel.weak"), "Exponential.Schanuel L", "WeakLogs L")
    need(signature("Exponential.relative"), "Exponential.Schanuel L", "Exponential.AlgebraicLogs L a",
         "AlgebraicIndependent", "Exponential.Lower L", "Fintype.card S")
    need(signature("Exponential.ordinary_units"), "Exponential.Schanuel L",
         "SignedOrbit", "Exponential.Bounds L (↥(unitField L e a)) (regulator L e O) x")
    need(signature("Exponential.smaller"), "Exponential.Schanuel L", "Degree.Presented L R B",
         "Exponential.Bounds L (↥(Degree.base L (Fintype.card I) B)) R x")
    source("ExpGraph", "LinearIndependent ℚ (L.value ∘ a) →",
           "Costs ℚ (Sum.elim a (L.value ∘ a)) (Fintype.card J)",
           "∀ i, Sum.elim x (L.value ∘ y) i ∈ known F (Set.range y ∪ Set.range g)",
           "n ≤ Fintype.card U")
    source("ExpBounds", "k*(k+z)+(w-z)*(w-k)", "Lower L F (ratio R x) q",
           "Lower L F (a • keep x x) (q-k)",
           "Lower L F (Sum.elim (ratio R x) (a • keep x x)) (s+(q-k))")
    print("Inverse Schanuel, relative parameter bound and both logarithm bases checked")

    need(signature("Supply.confined"), "Q b i ∈ known F ∅", "x r ∈ known F ∅",
         "AlgebraicIndependent F fun a => D a.1 a.2", "0 < defect (localPair (A + D * Q).mulVecLin) x",
         "fiber (localPair (A + D * Q).mulVecLin) x ≤ LinearMap.ker Q.mulVecLin")
    need(signature("Supply.dimension"), "Generic F B", "C i j ∈ known F ∅",
         "Fintype.card T + m = Fintype.card S", "Supply.restrictRows B C d",
         "k * (k + Fintype.card Z) + (k - 1) * m ≤ Fintype.card T")
    source("RootDisk", "z = 0 ∨ 1 < ((p : ℚ)-1) * v z", "(∀ i, inDisk p v (z i)) →",
           "LinearIndependent ℚ z → Costs ℚ (Sum.elim z (ex ∘ z)) (Fintype.card S)",
           "IsAlgebraic ℚ a ∧ inDisk p v (n • L y) ∧ ex (n • L y) = a * y^n")
    need(signature("LogTower.from_disk"), "LogTower.DiskLaws p v ex L",
         "LogTower.Numerical p v ex", "LogTower.Input L")
    source("TowerPower", "known ℚ (∅ : Set K) ≤ E.toSubfield", "base L ⊆ (E : Set K)")
    source("TowerState", "(x ∈ E ∧ L x = w) ∨ (L x ∈ E ∧ x = w)")
    source("RootChain", "0 < b → b ≤ m → n.choose b ≤ d →",
           "Schedule (n-b) (m-b) ds → Schedule n m (d :: ds)")
    source("RootBudget", "Within (0 :: xs) ys", "Within xs (d :: ys)",
           "b ≤ d → Within xs ys → Within (b :: xs) (d :: ys)")
    source("RootCriterion", "∃ F ds, Tower L E ds F ∧ Within ds budget ∧ ∀ i ∈ s, v i ∈ F")
    sig = signature("LogTower.inside_field")
    assert "Numerical" not in sig and "DiskLaws" not in sig and "LogTower.Constants" not in sig
    need(sig, "E ≤ B", "8 ≤ Fintype.card α", "s.card ≤ 3", "∀ i ∈ s, v i ∈ B",
         "s.card = 3 → LogTower.HasUnity B", "Permutation.Schedule (Fintype.card α) s.card budget",
         "LogTower.PureTower E ds F ∧ F ≤ B ∧ LogTower.Within ds budget ∧ ∀ i ∈ s, v i ∈ F")
    for name in ("criterion", "polynomial_criterion"):
        sig = signature("LogTower."+name)
        need(sig, "LogTower.DiskLaws p val ex L", "LogTower.Numerical p val ex",
             "LogTower.Constants L E", "↑E ⊆ ↑(known ℚ (LogTower.base L))",
             "Function.Injective v", "alternatingGroup α ≤ LogTower.groupOf v E",
             "39 + s.card ≤ Fintype.card α", "Fintype.card α ≤ 42",
             "LogTower.Obtain L E v s budget ↔ Permutation.Schedule (Fintype.card α) s.card budget")
    need(sig, "P ≠ 0", "∀ (x : K), (Polynomial.aeval x) P = 0 ↔ x ∈ Set.range v")
    need(signature("Permutation.three_planes"), "Permutation.Schedule 42 3 ds ↔",
         "Permutation.Pays [11480] ds ∨ Permutation.Pays [861,40] ds ∨",
         "Permutation.Pays [42,820] ds ∨ Permutation.Pays [42,41,40] ds")
    need(signature("Permutation.two_planes"), "Permutation.Schedule 42 2 ds ↔",
         "Permutation.Pays [861] ds ∨ Permutation.Pays [42,41] ds")
    print("Supplied columns, open disk, tower equivalence, subfield construction and degree lists checked")
    need(signature("Capitulation.Action.power"), "d + 1 < p", "Capitulation.Lower ρ d",
         "∃ a, (g * h) ^ p ^ r = ι (p ^ r • a) * (g ^ p ^ r * h ^ p ^ r)")
    need(signature("Capitulation.Action.exponent"), "Subgroup.closure S = ⊤",
         "∀ g ∈ S, g ^ p ^ r = 1", "(g : G) : g ^ p ^ r = 1")
    need(signature("Capitulation.control"), "q ^ p ^ r = 1 → q = 1",
         "f x = 1 ↔ ∃ b, j b = x", "j b ∈ Capitulation.powers G (p ^ r) ↔ ∃ c, p ^ r • c = b")
    need(signature("Capitulation.transition"), "b + 1 < p", "Function.Surjective ⇑small",
         "norm (large a) = small a", "Capitulation.trace p r (s - r) [u, v, w]",
         "large a = 0 ↔ ∃ c, p ^ s • c = a", "∃ a, f a = 1",
         "lift (small a) = p ^ (3 * (s - r)) • large a", "lift = 0 ↔ 3 * r ≤ 2 * s")
    print("Power maps, exponent, power subgroup intersection and sharp transition checked")

    need(signature("Capitulation.power_transfer"), "b + 1 < p", "(z.1 ^ p ^ z.2) c = c",
         "i c = g ^ p ^ k", "k + Capitulation.total ls = m",
         "i ((Capitulation.orbits p ls) c) = g ^ p ^ m")
    source("CapLift", "(f g)^n = 1 → f g ∈ Subgroup.closure (f '' {x : G | x^n = 1})",
           "∀ a, ∃ y ∈ U, x*y = ι a * (y*x) ∧ ∀ w, y*ι w = ι w*y")
    need(signature("Capitulation.Action.image_test"), "Capitulation.TorsionLift f (p ^ r)",
         "Capitulation.Primitive ι U x", "(∀ g ∈ U, (g ^ p ^ m) ^ p ^ j = 1) ↔",
         "∀ g ∈ U, (f g ^ p ^ m) ^ p ^ j = 1")
    need(signature("Capitulation.Action.corrected"), "f x = 1 ↔ ∃ a, x = ι a",
         "∃ a, f (g ^ p ^ m * ι (p ^ m • a)) = f g ^ p ^ m",
         "(g ^ p ^ m * ι (p ^ m • a)) ^ p ^ j = 1 ∧ ι a ∈ U")
    need(signature("Capitulation.envelope_test"), "Capitulation.Family L P",
         "Capitulation.Scales n B (Capitulation.weighted L T) ↔",
         "∃ j, Capitulation.Scales n (Capitulation.envelope (P j) B) T")
    source("CapCost", "n.hi + a.lo ≤ w ∧ n.mid + a.mid ≤ w ∧ n.lo + a.hi ≤ w",
           "max a.hi ((a.size+1)/2)", "max (max (n.hi+a.lo) (n.mid+a.mid)) (n.lo+a.hi) - n.size")
    need(signature("Capitulation.over_bases"), "(∃ u n, n.size = m ∧ (A u).fits n m) ↔",
         "fun u => (A u).cost) ≤ m")
    need(signature("Capitulation.over_bases_prescribed"), "(∃ u, (A u).fits n (n.size + j)) ↔",
         "fun u => (A u).remaining n) ≤ j")
    need(signature("Capitulation.Shape.cyclic_minimum"), "r - min m s")
    print("Transfer in arbitrary layers, projected exponents and principalization costs checked")

    need(signature("Duo.existence"), "defect (Duo.loc A B) x = 1",
         "(∃ u, u ≠ 0 ∧ A u = 0) ∧ ∃ v, v ≠ 0 ∧ B v = 0")
    need(signature("Ram.negative_iff"), "Nat.Prime p", "0 < a", "2 ≤ t",
         "Ram.Negative p a t ↔ p = 2 ∧ ∃ k, t = 2 ^ k")
    need(signature("RealControl.consecutive"), "2 ^ e • x = 0", "u ^ 2 ^ j = 1",
         "Coinvariants u q", "Coinvariants (u ^ 2) q'", "Function.Injective ⇑f",
         "u = 1 ∧ Function.Bijective ⇑q")
    need(signature("RealControl.extension_image"), "TrivialMod (u ^ m) 2", "2 * m ∣ n",
         "i (N x) = x + (u ^ n) x", "x ∈ i.range ↔ ∃ z, x = 2 • z")
    need(signature("Moving.mixed"), "Nat.Prime p", "p ^ a • x = 0", "Moving.Separated T",
         "Commute u T", "(u + 1) ^ p ^ m = 1", "Moving.Separates fun n => (T + 1) ^ p ^ n * (u + 1) - 1")
    need(signature("Moving.test"), "Moving.Separates v", "u ^ m = 0", "Function.Injective ⇑T",
         "(Moving.op u (v n)) y = f n) ↔ x = 0 ∧ ∃ b, T b = q")
    need(signature("Moving.stable"), "Moving.Projection L P Q", "Moving.Changes P f",
         "∃ b, Moving.Changes Q b", "Moving.ConstantImages g w f")
    need(signature("TwoPlaces.factor"), "Function.Surjective ⇑q", "TwoPlaces.Unramified q d",
         "q x ∈ commutator G", "∃! y, y ∈ q.ker ∧ y⁻¹ * x ∈ commutator H")
    need(signature("TwoPlaces.base_congruence"), "p ^ s ≡ p ^ t * u [MOD p ^ c]",
         "p ^ t ≡ p ^ s * v [MOD p ^ c]", "s + t + a = m + c",
         "s = t ∧ s < c ∧ s ≤ m ∧ c - s ≤ a", "1 ≡ u [MOD p ^ (c - s)]")
    need(signature("TwoPlaces.transitions"), "a + d = b + s + t", "a - s = a - t",
         "min a (k - d + max s t)", "a - s = a - max s t", "b ≤ k - s ↔ s = d ∧ t = d")
    print("Two-place criteria, ramification, control, moving layers and norm transitions checked")

    need(signature("Slice.reduce"), "hx : x ≠ 0", "Slice.Split L x C", "OnThin L x (n + 1)",
         "∃ U ≤ C, Thin L U ∧ n ≤ Module.finrank K ↥U")
    need(signature("Slice.test"), "Separates A", "z ≠ 0", "Slice.Split A z D",
         "z ∈ closure {v | v ≠ 0 ∧ 2 ≤ defect A v} ↔ Slice.Plane A D")
    need(signature("Disc.disc_solution"), "Disc.applyMap A PadicInt.toZMod = Disc.good (ZMod 233)",
         "∃ x, Disc.system A x = 0 ∧ Disc.red x = Disc.seed")
    need(signature("Disc.specialize"), "Disc.point (Disc.applyMap R (Disc.incl p))",
         "Disc.point (Disc.applyMap R PadicInt.toZMod)")
    need(signature("Disc.two_discs"), "Separates L", "PadicInt.toZMod t = 0",
         "Disc.good (ZMod 233)", "PadicInt.toZMod t = 1", "Disc.bad (ZMod 233)",
         "¬Slice.Test ℚ_[233] {t | z t ∈ closure {v | v ≠ 0 ∧ 2 ≤ defect L v}}")
    print("Complementary plane criterion, lifting, specialization and nonconstructibility checked")

    need(signature("Disc.affine_parameter"), "∃ u v, ∀ (t : Disc.Local), Disc.parameter M t = u + t • v")
    need(signature("Disc.regulator_line"), "Matrix.map M PadicInt.toZMod = Disc.residue",
         "(Disc.parameter M t).2 12 = t", "(Disc.parameter M t).2 13 = 1",
         "defect (signed (Matrix.map M (Disc.incl 233)).mulVecLin) (Disc.parameter M t) = 0",
         "¬Slice.Test Disc.Local {t | Disc.parameter M t ∈ closure {v | v ≠ 0 ∧ 2 ≤ defect")
    need(signature("Factors.Family.index"), "Factors.Family S d", "S i ≤ H", "¬S i ≤ J",
         "∏ i ∈ s, d i ≤ J.relIndex H")
    source("FactorIndex", "weights : ∀ i, Weight (S i) (d i)",
           "apart : ∀ i j, i ≠ j → Apart (S i) (S j)")
    source("FactorPairs", "simple : IsSimpleGroup A", "size : n*n ≤ Nat.card A",
           "price : ∀ T : Subgroup A, T ≠ ⊤ → n ≤ T.index")
    source("FactorBatches", "t ⊆ s → ∏ i ∈ t, d i ≤ b",
           r"Batches d (s \ t) ds → Batches d s (b :: ds)", "(ds.map (Nat.log b)).sum")
    need(signature("LogTower.batch_criterion"), "LogTower.DiskLaws p val ex L",
         "LogTower.Numerical p val ex", "LogTower.Constants L E", "known ℚ (LogTower.base L)",
         "Function.Injective v", "Factors.Family S d", "S i ≤ LogTower.groupOf v E",
         "g (j i) ≠ j i", "LogTower.Limit E (v (j i)) (d i)",
         "LogTower.Obtain L E (v ∘ j) s budget ↔ Factors.Batches d s budget")
    need(signature("LogTower.free_five"), "LogTower.Stable E v", "LogTower.HasUnity E",
         "v 0 ∈ E", "LogTower.PureTower E ds F", "∀ a ∈ ds, a = 0", "∀ (i : Fin 5), v i ∈ F")
    need(signature("LogTower.five_choices"), "LogTower.ClosedBlocks E v",
         "LogTower.Obtain L E (fun i => v (i, j i)) s budget ↔ s.card ≤ Factors.room 5 budget")
    need(signature("LogTower.quintic_criterion"), "LogTower.DiskLaws p val ex L",
         "LogTower.Numerical p val ex", "(P i).natDegree = 5", "Function.Injective v",
         "(Polynomial.aeval x) (P i) = 0 ↔ x ∈ Set.range fun y => v (i, y)",
         "(LogTower.block i).range ≤ LogTower.groupOf v E",
         "LogTower.ObtainAll L E v s budget ↔ s.card ≤ Factors.room 5 budget")
    source("FactorAll", "Tower L E ds F ∧ Within ds budget ∧ ∀ i ∈ s, ∀ y, v (i,y) ∈ F")
    print("Full regulator line, independent factors, ordered batches and all quintic roots checked")


if __name__ == "__main__":
    check((LEAN/"verify.log").read_text("utf8"))
