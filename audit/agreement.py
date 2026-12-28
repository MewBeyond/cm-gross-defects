"""Cross-check the ten published statements, theorem references and tables.

This checks literal text and selected structural invariants. Reading the
proofs and reviewing the arithmetic interfaces remain necessary.
"""
import ast
import hashlib
from pathlib import Path
import re

import octic

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

ROOT = Path(__file__).resolve().parents[1]


def read(name):
    return (ROOT/name).read_text(encoding="utf8")


def claims():
    commands = re.findall(r"^\\newcommand\{\\result([A-J])\}\{(.*)\}$",
                          read("paper/claims.tex"), re.M)
    assert [k for k, _ in commands] == list("ABCDEFGHIJ")
    main = read("paper/main.tex")
    intro = read("paper/problem.tex")
    article = read("lean/Article.lean")
    check = read("lean/Check.lean")
    md = read("README.md")
    assert r"\input{claims}" in main and r"\input{problem}" in main
    assert re.findall(r"\\secmark\{([A-J])\}\\result([A-J])\\par", main) == [
        (k, k) for k in "ABCDEFGHIJ"]
    assert re.findall(r"\\begin\{mainthm\}.*?\\label\{thm:([A-J])\}\s*"
                      r"\\result([A-J])\s*\\end\{mainthm\}", intro) == [(k, k) for k in "ABCDEFGHIJ"]
    quoted = re.findall(r"/-! ### ([A-J])\n\n([^\n]+)\n-/", article)
    assert commands == quoted
    assert commands == re.findall(r"^### ([A-J])\. [^\n]+\n\n([^\n]+)$", md, re.M)
    assert "由 **Gemini 4 Neon** 与 **GPT-6.3 Astra** 一起完成" in md.splitlines()
    names = [["locus", "arbitrary_locus"], ["generic_support", "families"], ["formula"], ["bounds", "ranks", "global_bounds", "spectrum", "smaller"],
             ["chart_test", "arithmetic_checks", "conclusion509", "conclusion1619",
              "field509", "field1619", "octic509", "octic1619",
              "characters509", "characters1619", "principal509", "principal1619",
              "diagonal509", "diagonal1619"], ["real_box", "typical"],
             ["two_fields", "different_fields", "same_character", "permutation_modules",
              "diagonal_first", "diagonal_second", "positive_second"],
             ["local_equivalence", "finite_localization", "cyclic_first", "cyclic_second",
              "class_first", "class_second"],
             ["norm_descent", "norm_first", "norm_second"],
             ["good_planes", "one_commutator", "local_lifting", "third_weight",
              "model_minimum", "ordinary_minimum"]]
    assert len(names) == len(commands)
    for (k, sentence), group in zip(commands, names):
        part = article.split("/-! ### "+k+"\n")[1].split("/-! ###")[0]
        assert re.findall(r"^theorem (\w+)", part, re.M) == group
        for name in group:
            qualified = "Gross.Article."+name
            assert check.count("#check "+qualified+"\n") == 1
            assert check.count("#print axioms "+qualified+"\n") == 1
        assert ("WeakLogs" in part) == (k == "D")
        print(k, hashlib.sha256(sentence.encode()).hexdigest()[:16], " ".join(group))
    print("Ten claims identical in both TeX uses, Lean documentation and README")


def ints(s):
    return list(map(int, re.findall(r"-?\d+", s)))


def flat(a):
    if isinstance(a, int):
        return [a]
    return [n for x in a for n in flat(x)]


def conv(p, q):
    out = [0]*(len(p)+len(q)-1)
    for i, x in enumerate(p):
        for j, y in enumerate(q):
            out[i+j] += x*y
    return out


def inverse_check(p, r, units, c, d, m, t, text=None):
    # Obtain inverse witnesses from Lean as plain tuples. Test them by
    # multiplying in the reverse order from the formal right inverse test.
    if text is None:
        source = read("lean/Gross/FrameChecks.lean")
        text = source.split(f"theorem unit{p} ")[1].split("theorem unit")[0]
    items = [ast.literal_eval(v) for v in re.findall(
        rf"(?:large|small) {p}\s+(\(\([0-9,()]*?\)\))", text)]
    assert len(items) == 9
    tables = [[list(row) for row in a] for a in items]
    pairs = [[e, row] for e, row in zip(octic.ident(4), r)]
    raw = [a+b for a, b in [(pairs[0], pairs[1]), (pairs[2], pairs[3])]]
    aug = units+[[0, 0, 0, 1]]
    trans = tables.pop(1)
    assert octic.mul(trans, raw[0], p) == raw[1]
    blocks = [[a[j:j+2] for a in trans[i:i+2]] for i in [0, 2] for j in [0, 2]]
    assert blocks[:2] == [c, d]
    assert octic.mul(m, blocks[2], p) == c
    assert octic.mul(m, blocks[3], p) == octic.mul(t, d, p)
    for a, b in zip([aug, r] + raw + blocks, tables, strict=True):
        assert octic.mul(b, a, p) == octic.ident(len(a))


def data():
    examples = read("paper/examples.tex")
    tables = re.findall(r"\\begin\{tabular\}.*?\\hline\s*(.*?)\\end\{tabular\}",
                        examples, re.S)
    assert len(tables) == 6
    def rows(t):
        t = t.replace(r"\hline", "").replace("[5pt]", "")
        t = t.replace(r"\begin{pmatrix}", "").replace(r"\end{pmatrix}", "")
        return [ints(line) for line in t.splitlines() if ints(line)]
    gens, lifts, minors, chart, square, reps = map(rows, tables)
    matrices = re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", examples, re.S)
    matrices = [m for m in matrices if any(c.isdigit() for c in m)]
    assert list(map(len, (gens, lifts, minors, chart, square, reps, matrices))) == [
        8, 2, 2, 2, 2, 2, 6]
    lean = read("lean/Gross/OcticData.lean")
    for j, p in enumerate((509, 1619)):
        plus, a, minus, t, delta, _ = octic.EXPECTED[p]
        b, u, c, d, m, minors0, dt, di = octic.EXTRA[p]
        for i, (r, h, g) in enumerate(octic.GENERATORS[p]):
            assert gens[4*j+i] == ([p] if i == 0 else []) + [r, h] + g
        inverse_check(p, a, u, c, d, m, t)
        assert lifts[j] == [p]+b
        assert minors[j] == [p, plus, minus]+minors0
        assert chart[j] == [p]+flat([c, d, m])
        assert square[j] == [p]+flat(t)+[dt, di, delta]
        assert ints(matrices[2*j]) == flat(u)
        assert ints(matrices[2*j+1]) == flat(a)
        s = lean.split(f"def at{p} : Table :=")[1].split("\n\n")[0].strip()
        row = ast.literal_eval(s.replace("⟨", "(").replace("⟩", ")"))
        assert row[0] == p and len(row[1]) == 4
        for i, (r, lift, h, g, fac, q) in enumerate(row[1]):
            assert (r, h, g) == octic.GENERATORS[p][i] and lift == b[i]
            z = conv(octic.G, q)
            z[0] += p**h
            assert conv(g, fac) == z
        assert flat(row[2:]) == flat([u, a, c, d, m, t, minors0, plus, minus, delta])
    assert reps == [[w]+flat(val) for w, val in octic.WITNESSES.items()]
    tab = read("paper/construction.tex").split(r"\hline")[1].split(r"\end{tabular}")[0]
    for k in range(2, 6):
        row = ints(tab.strip().splitlines()[k-2])
        need = lambda j: (k-1)*(2**j-1)+j
        assert row == [k, need(k)]+[need(j) for j in reversed(range(k))]+[k-1]
    planes = read("paper/complements.tex").split(r"\hline")[1].split(r"\end{tabular}")[0]
    witnesses = octic.witnesses(octic.EXPECTED[1619][1], 1619, 1)
    assert rows(planes) == [flat(record) for record in witnesses]
    print("Eight numerical tables and six modular matrices agree")
    print("Sixteen modular inverse witnesses agree in reverse order")
    print("Eight product certificates agree coefficient by coefficient")


def extra_tables():
    import json
    import degree18
    import digits
    import fields
    import odd

    m = read("paper/fields.tex").split(r"R_0=\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0]
    assert ints(m) == flat(fields.R)
    index = read("paper/index.tex")
    rows = index.split(r"\hline")[1].split(r"\end{array}")[0]
    assert ints(rows) == [x for k in range(2, 6)
                          for x in (k, (4**k-1)//3, odd.threshold(k, 0), (k-1)*2**k+1)]
    high = read("paper/higher.tex")
    rows = high.split(r"\hline")[1].split(r"\end{tabular}")[0]
    rows = [ints(u) for u in rows.strip().splitlines()]

    def poly(tex):
        terms = re.findall(r"[+-]?[^+-]+", tex)
        out = [0]*10
        for term in terms:
            n, _, power = term.partition("T")
            exp = 0 if "T" not in term else int(power.strip("^") or 1)
            out[exp] += int(n+"1" if n in ("", "+", "-") else n)
        while not out[-1]:
            out.pop()
        return out

    for name, q in [("f", degree18.F), ("A", degree18.A)]:
        string = high.split(name+"(T)&=")[1].split(",")[0]
        assert poly(string) == q
    for row, p in zip(rows, degree18.PRIMES, strict=True):
        d = json.loads(read(f"audit/local/{p}.json"))
        a, b, R = digits.local_matrix(d)
        types = degree18.TYPES[p]
        assert sum(types) == 42
        n = types.count(1)
        assert row == [p, a, b]+types+[n, 2 if n else 1]
    assert "14686,49583,98730" in high and "156050" in high
    assert str(42*41*40) in high and str(81-3*9) in high
    assert "4449" in high
    import ramified
    ram = read("paper/ramified.tex")
    for name, q in [("f", ramified.F), ("g", ramified.G)]:
        string = ram.split(name+"(T)&=")[1].splitlines()[0].rstrip(r",\. ")
        assert poly(string) == q
    for name, q in zip("ABC", (ramified.A, ramified.B, ramified.C)):
        assert ints(ram.split(name+"&=(")[1].split(")")[0]) == q
    seven = ram.split(r"\label{eq:sevenunits}")[1].split(r"\hline")[1].split(r"\end{array}")[0]
    for row, u, v in zip(seven.strip().splitlines(), *ramified.UNITS, strict=True):
        assert list(map(ints, row.split("&"))) == [u, v]
    tame = ram.split(r"\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0]
    matrix = []
    for u in ramified.equivalent.UNITS:
        a = ramified.power(ramified.equivalent.F, u, 58*59**2, 59**4)[1:]
        assert all(x % 59**2 == 0 for x in a)
        matrix.append([x//59**2 for x in a])
    assert ints(tame) == flat(matrix)
    assert r"\det\equiv 46\cdot59\pmod{59^2}" in ram
    assert ramified.det(matrix) % 59**2 == 46*59
    assert r"2^{14}\bmod 2^{15}" in ram
    for f, units in zip((ramified.F, ramified.G), ramified.UNITS):
        assert ramified.log_minor(f, units, 2, 4, 16) == 2**14
    print("Septics, cubic coefficients, twelve units and three ramified minors agree")
    import binary
    import dyadic
    d = read("paper/dyadic.tex")

    def array(name):
        return (d.split(r"\label{eq:"+name+"}")[1].split(r"\hline")[1]
                .split(r"\end{array}")[0].strip())

    units = [tuple(ints(x)) for x in re.findall(r"\(([^()]*)\)", array("binaryunits"))]
    assert units == [v for n in (1, 2, 4) for v in dyadic.UNITS[n]]
    logs = [ints(line) for line in array("binarypower").splitlines()]
    assert logs == [[n]+[sum(min(s, t) for t in b) for s in range(1, 2+max(b))]
                    for n, b in dyadic.BETA.items()]
    assert ints(array("sevenbeta")) == [1, 1, 1, 1]
    assert r"(j,j+1)" in array("sevenbeta")
    counts = [ints(line) for line in array("binaryexamples").splitlines()]
    assert counts == [[r]+binary.expected(4, dyadic.BETA[4], r) for r in range(1, 6)]
    assert binary.expected(1, [1], 4) == [6, 2]
    assert binary.expected(2, [1, 1], 3) == [36, 24, 4]
    assert "36,24,4" in d
    print("Dyadic units, local powers, elementary divisors and field counts agree")
    import triples
    j = read("paper/triples.tex").split(r"\label{eq:ranks3}")[1]
    ranks = j.split(r"\hline")[1].split(r"\end{array}")[0].strip().splitlines()
    assert len(ranks) == 2
    for i, row in enumerate(ranks):
        counts = triples.distribution(101, 1, i)
        assert ints(row) == [i+1, *[counts[(1,)*n] for n in range(4)], sum(counts.values())]
    import inertia
    nr = read("paper/vanishing.tex").split(r"\label{eq:zerorank}")[1]
    td = nr.split(r"\hline")[1].split(r"\end{array}")[0].split("&", 1)[1]
    md = read("README.md").split("| Extensions with $X(E)=0$ |")[1].splitlines()[0]
    weights = inertia.canonical(1)[1]
    assert ints(td) == ints(md) == [weights[(1,)*i] for i in range(1, 6)]
    print("Ordinary vanishing counts match in the paper and README")
    print("Matrix of order six, four thresholds, seven prime rows and class-three ranks agree")


def residue_tables():
    import descent as comp
    from collections import Counter
    from itertools import permutations
    from fractions import Fraction
    from math import comb
    table = read("paper/descent.tex").split(r"\label{eq:descentcounts}")[1]
    table = table.split(r"\hline")[1].split(r"\end{array}")[0].strip().splitlines()
    assert len(table) == 7
    comp.field(29)
    R = comp.regulator()
    A = comp.line(R)
    Z = (0, 1, 2, 3, 4, 7)
    S, (a, b) = comp.parametrization(R, Z)
    p = comp.p
    md = read("README.md")
    proof = read("lean/Gross/DiscBad.lean")
    lift = read("lean/Gross/DiscGood.lean")
    seed = ints(lift.split("def seed")[1].split(":=")[1].splitlines()[0])
    cols = [ints(x) for x in re.findall(r"have h[012] : deriv !\[([\d,]+)\]", lift)]
    assert len(cols) == len(seed) == 3

    def mark(t):
        return [(v*t+w) % p for v, w in zip(a, b)]

    for t, key in enumerate(("good", "bad")):
        _, L, N = comp.restriction(R, Z, S, mark(t))
        C = comp.tr(N)
        assert C[6:] == comp.eye(4)
        assert not comp.kernel([r[:6] for r in L])
        certificate = proof.split("def "+key+" ")[1].split(":=")[1].split("\n\n")[0]
        assert ints(certificate) == sum(C[:6], [])
        if t == 0:
            def system(z):
                u, v, w = z
                i, j, k, l, m, n = comp.mv(C[:6], [1]+z)
                return [(i*v-j+l*m) % p, (i*w-k+l*n) % p, (m*w-n*v+u) % p]
            assert system(seed) == [0, 0, 0]
            for col, e in zip(cols, comp.eye(3), strict=True):
                r1, r2 = (system([x+s*y for x, y in zip(seed, col)]) for s in (1, -1))
                assert [(x-y)*pow(2, -1, p) % p for x, y in zip(r1, r2)] == e
        else:
            # Extract the polynomial in the checked elimination theorem.
            pol = proof.split("∃ t : F, t^5 + ")[1].split(" = 0")[0]
            leading = ints(pol)
            assert leading[1::2] == [4, 3, 2, 34]
            assert leading[::2] == [117, 12, 35, 183]
    rows = {}
    for line in table:
        x, rest = line.split("&", 1)
        typ = tuple(ints(x))
        i, j, t, *coeff = ints(rest)
        kind, h, shift = comp.check_one(R, Z, S, mark(t))
        assert typ == kind and h == coeff+[1] and shift == 0 and A[typ] == i
        rows[typ] = j
    comp.field(79)
    B = comp.isolated(comp.regulator())
    assert rows == dict(B) and set(A) == set(B)
    counts = Counter()
    for typ, val in A.items():
        counts[typ.count(1)] += val
    actual = md.split("| Number of rational thin three-spaces through the point |")[1]
    assert [ints(row) for row in actual.splitlines()[2:7]] == [list(t) for t in sorted(counts.items())]
    assert sum(counts.values()) == 234 and counts[0] == 77
    assert "157 of the 234 discs" in md and 234-counts[0] == 157
    assert "598 of 1716" in md and 13*sum(B.values()) == comb(13, 6) == 1716
    assert 13*sum(B[t] for t in B if 1 not in t) == 598
    curve = read("paper/cover.tex")
    data = curve.split(r"\label{eq:branches}")[1].split(r"\end{array}")[0]
    d, sheets = [row.split("&")[1:] for row in data.splitlines() if "&" in row]
    pattern = {ints(x)[0]: tuple(ints(y)) for x, y in zip(d, sheets, strict=True)}
    assert pattern == {11: (1, 2), 13: (3,), 27: (1, 2), 117: (1, 1, 1)}
    assert sum(pattern) == 168 and -10+sum(pattern) == 2*80-2
    for f in range(1, 400):
        missing = sum(u for u, v in pattern.items() if f % u == 0 and all(f % (u*m) for m in v))
        assert missing == (13 if f % 13 == 0 and f % 39 else 0)
    perms = list(permutations(range(5)))
    assert Fraction(sum(any(j == k for j, k in enumerate(g)) for g in perms), len(perms)) == Fraction(19, 30)
    assert all(s in md for s in ("genus $80$", "$168$ simple branch points", r"$13\mid f$",
                                 r"$39\nmid f$", "$19/30$"))
    two = read("paper/twoplaces.tex")
    assert r"(5(n-a)+1)\varphi(2^a)" in two and r"(5(n-a)+1)\varphi(2^a)" in md
    print("Jacobi charts, right inverse, seven quintics, descent counts, branch and two-place data agree")


def paper_table(file, key):
    src = read(f"paper/{file}.tex")
    header = r"\label{eq:" + key + "}"
    assert src.count(header) == 1
    block = src.split(header)[1].split(r"\end{array}")[0]
    if key != "newbranches":
        block = block.split(r"\hline")[-1]
    return [[ints(cell) for cell in row.split("&")] for row in block.splitlines() if "&" in row]


def period_tables():
    import json
    from collections import Counter
    from math import comb, lcm
    import descent as D
    import normal
    import cover
    from quintics import TYPES
    D.field(29)
    R = D.regulator()
    lean = read("lean/Gross/DiscData.lean")
    res = ints(lean.split("def residue")[1].split(":=")[1].split("\n\n")[0])
    inv = ints(lean.split("def rinv")[1].split(":=")[1].split("\n\n")[0])
    assert res == flat(R)
    assert inv == flat(D.solve(R, D.eye(14)))

    md = read("README.md")
    article = read("paper/normal.tex")
    dense = re.sub(r"\s|\\qquad|&|\\\\", "", article)
    for q in (53, 29):
        values = json.loads(read(f"audit/periods{q}.json"))
        params = [values[x] for x in ("q", "d", "n", "p", "w")]
        assert "".join(map(str, params)) in dense
        R = normal.regulator(q)
        for data in [values["a"], values["b"], values["r"], R[0]]:
            assert "("+",".join(map(str, data))+")" in dense
    assert "(7942144,2495784),(106496,857725)" in dense
    H = tuple(range(6))
    _, uv = normal.slice_space(R, H)
    for data in uv:
        assert "("+",".join(map(str, data[6:]))+")" in dense
    cover.p, cover.Z = D.p, H
    disc, _ = cover.projections(cover.pencil(R, normal.slice_space))
    for block in [disc[:5], disc[-5:]]:
        assert "("+",".join(map(str, block))+")" in dense
    assert "168688,1193223" in dense and all(cover.at(disc, u) == 0 for u in [168688, 1193223])
    degrees, sheets = paper_table("normal", "newbranches")
    assert flat(degrees) == [1, 1, 17, 28, 54, 67]
    assert sheets[1:] == [[3], [1, 2], [1, 2], [1, 2], [1, 2], [3]]
    assert sum(flat(degrees)) == 168

    main = paper_table("normal", "normalcounts")
    assert [tuple(x[0]) for x in main] == list(TYPES)
    values = [flat([row[k] for row in main]) for k in range(1, 4)]
    assert values == [[16, 152, 245, 217, 418, 299, 369],
                      [212, 2104, 3903, 3016, 5991, 3943, 4855],
                      [10866, 106700, 213201, 160280, 320567, 213571, 256847]]
    marks = []
    for p, d, cases in zip([2526299, 1282033, 1282033], [13, 14, None], values, strict=True):
        extra = int(d is None)
        solved = sum(val for val, t in zip(cases, TYPES, strict=True) if 1 in t) + extra
        flags = sum(val*t.count(1) for val, t in zip(cases, TYPES, strict=True)) + extra
        if d:
            total = comb(d, 13)*comb(13, 6)
            assert sum(cases) == total
            marks.append([2*d, p, total, solved, total-solved, flags])
        else:
            assert sum(cases)+2 == p+1 and (solved, flags) == (811615, 1281680)
            assert str(flags+2) in dense and str(solved) in dense
            for v in (flags, solved):
                assert f"{v:,}" in md and str(v) in read("paper/quintics.tex")
    assert marks == [flat(row) for row in paper_table("normal", "periodfields")]
    print("Regulator arrays, marked counts and branch data agree")

    data = json.loads(read("audit/fibres53.json"))
    table, directions, signs = [], [], Counter()
    for z, degree in [(4, 70), (5, 165)]:
        rows = data[str(z)]
        assert len(rows) == comb(13, z)
        assert all(sum(map(abs, entry[0])) == degree for entry in rows)
        C = Counter(e for entry in rows for e in entry[0])
        assert sum(C.values()) == {4: 3443, 5: 7349}[z]
        signs.update(-e for entry in rows for e in entry[0] if e < 0)
        table.append([z, C[1]+C[-1], C[1], C[-1]])
        directions.append([z, 13-z, degree, 5, 2, 2*degree])
    a, b, c = marks[0][2:5]
    table.append([6, a, b, c])
    directions.append([6, 7, 1, 6, 5, 5])
    assert directions == [flat(row) for row in paper_table("multiple", "allmarks")]
    for j, value in ((2, 264121), (5, 533390)):
        assert sum(comb(13, row[0])*row[j] for row in directions) == value
        assert f"{value:,}" in md and str(value) in read("paper/multiple.tex")
    assert table == [flat(row) for row in paper_table("clusters", "allbase")]
    summary = md.split("| Silent pairs | Rational directions |")[1].splitlines()[2:6]
    assert [ints(row) for row in summary] == table + [[sum(v) for v in zip(*table)][1:]]
    assert sum(signs.values()) == 5462 and max(signs) == 165
    signed = [flat(row) for row in paper_table("clusters", "allbe")]
    assert signed == [[v]+[signs[e] for e in range(v, v+11)] for v in range(1, 166, 11)]
    clusters = read("paper/clusters.tex")
    weights = [sum(e*m for e, m in signs.items() if (e & -e) == 2**j) for j in range(8)]
    assert ", ".join(map(str, weights)) in clusters and max(weights) == 67497
    assert all(signs[2**j] for j in range(8)) and all(signs[e] for e in range(1, 166, 2))
    assert lcm(256, 5) == 1280
    for word in (r"1280\mid f", r"2\operatorname{lcm}(1,2,\ldots,165)"):
        assert word in clusters and word in md
    print("Multiple fibres, all 165 signed counts and extension thresholds agree")


def decic_tables():
    import decic as C
    from descent import eye, solve
    S = read("paper/scroll.tex")
    md = read("README.md")
    compact = re.sub(r"\s", "", S)
    data = C.DATA
    assert len(data) == len({d["p"] for d in data}) == 1024
    for op in (min, max):
        assert str(op(d["p"] for d in data)) in compact
    for name in ("a", "b"):
        assert name+"=("+",".join(map(str, C.FIXED[name]))+")" in compact
    for name in ("q", "d", "n"):
        assert f"{name}={C.FIXED[name]}" in compact
    table = [flat(row) for row in paper_table("scroll", "deciclabels")]
    assert len(table) == len({row[0] for row in table}) == 7
    for p, a, b, d, n in table:
        k = a+32*b
        assert data[k]["p"] == p
        M = C.regulator(k)
        va, ds = C.labels(M)
        vb, hs = C.labels(solve(M, eye(5)))
        assert (va, vb, C.O.det(M) % p, C.count(M, 1)) == (a, b, d, n)
        if p == 617:
            for v in (ds, hs, data[k]["r"]):
                assert "("+",".join(map(str, v))+")" in compact
            assert f'w_0={data[k]["w"]}' in compact
            assert flat(M) == ints(S.split(r"\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0])
            assert a == 0 and b.bit_count() == 3 and str(n) in md
            layers = (p-4)*n+10
            assert str(layers) in S and f"{layers:,}" in md
        if p == 2663:
            assert a.bit_count() == 4 and b == 8
    assert "1,024" in md and "1024" in S
    print("Degree ten, seven arithmetic rows, third curve counts and depth one agree")


if __name__ == "__main__":
    claims()
    data()
    extra_tables()
    residue_tables()
    period_tables()
    decic_tables()
