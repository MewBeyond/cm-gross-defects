"""Compare the two fields, labels, inverses and integral charts across the sources."""
import ast
from itertools import combinations
import re

from agreement import conv, flat, ints, inverse_check, read
import equivalent as pair
import layers
import octic

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

p = pair.p


def source(name):
    return read(f"lean/Gross/{name}.lean")


def literals(data, label, split=False, second=False):
    raw = data.split("def "+label+" ", 1)[1].split(":=", 1)[1].split("\n\n")[0].split("\ndef ")[0]
    if split:
        raw = raw.split("if s then")[1].split("else")[int(not second)]
    return ast.literal_eval(raw.strip().replace("⟨", "(").replace("⟩", ")").replace("plusRows", "[]"))


def products(data, second, d, gens, t, y):
    ordinary = literals(data, "ordinary")
    divisors = literals(data, "generators", True, second)
    assert [a for _, a, _, _, _ in ordinary] == pair.UNITS
    assert [h for h, _, _, _, _ in ordinary] == [0]*3 and len(divisors) == 4
    for i, (h, a, b, k, q) in enumerate(divisors+ordinary):
        nr = conv(d, conv(b, b))
        for j, v in enumerate(conv(a, a)):
            nr[j] += v
        rhs = conv(pair.F, q)
        rhs[0] += p**h
        assert conv(nr, k) == rhs
        if i < 4:
            digits = a+b if second else [
                sign*z for j, row in enumerate(zip(a, b)) for sign in [(-1)**j] for z in row]
            assert (h, digits) == gens[i] and 24 % h == 0
        else:
            assert not any(b)
        for j, (r, s) in enumerate(zip(t, y, strict=True)):
            for sign in (1, -1):
                val = octic.value(a, r)+sign*s*octic.value(b, r)
                assert layers.valuation(val, p, 26) == (h if i == j and sign == 1 else 0)


def twins():
    data = source("TwinData")
    text = read("paper/equivalent.tex")
    mats = re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", text, re.S)
    numeric = [ints(m) for m in mats if len(ints(m)) >= 4]
    assert flat(pair.S) in numeric
    tables = re.findall(r"\\begin\{tabular\}.*?\\hline\s*(.*?)\\end\{tabular\}", text, re.S)
    assert len(tables) == 2
    tables = [[ints(r) for r in tbl.splitlines()] for tbl in tables]
    assert tables[0] == [[i]+x for i, (h, x) in enumerate(pair.A_GEN, 1) if h == 8]
    assert tables[1] == [row for i, (h, x) in enumerate(pair.B_GEN, 1)
                         for row in ([i, h]+x[:4], x[4:])]
    assert literals(data, "fList") == pair.F
    q = p**26
    t = literals(data, "tLift")
    assert list(t) == [pair.root(pair.F, i, q) for i in pair.THETA]
    for side, d, labels, gens in [(False, pair.T, pair.ALPHA, pair.A_GEN),
                                  (True, pair.B, pair.BETA, pair.B_GEN)]:
        assert literals(data, "radList", True, side) == d
        y = literals(data, "yLift", True, side)
        assert list(y) == [pair.root([octic.value(d, r), 0, 1], i, q)
                           for r, i in zip(t, labels, strict=True)]
        products(data, side, d, gens, t, y)
        u, r, _ = pair.compute(d, labels, gens, 1)
        assert u == literals(data, "plusRows")
        prime, _, _, a, c, d0, m, z, minors, plus, minus, delta = literals(data, "table", True, side)
        assert prime == p and flat(a) == flat(r)
        assert flat(z) == flat(octic.chart(r, p)[0])
        assert flat(u) in numeric and flat(r) in numeric and flat(z) in numeric
        assert plus == octic.det([v[:3] for v in u]) % p
        assert minus == octic.det(r) % p and delta == octic.chart(r, p)[1] % p
        pairs = [[e, row] for e, row in zip(octic.ident(4), r)]
        assert minors == [octic.det(i+j) % p for i, j in combinations(pairs, 2)]
        assert ",".join(map(str, minors)) in text
        checks = source("TwinFrames").split("theorem unit_"+str(side).lower()+" ")[1]
        checks = checks.split("theorem unit_")[0].split("theorem invertible")[0]
        blocks = [[[x for x in row] for row in mat] for mat in (c, d0, m, z)]
        inverse_check(p, r, u, *blocks, text=checks)
    print("Both octics: 12 lifted labels, 11 products, 16 inverses, all generators and matrices")


def layers_check():
    data = source("LayerTables")
    solve = re.findall(r"large 101\s+(\(\([0-9,()]*?\)\))", data)
    assert len(solve) == 2
    paper = read("paper/finite.tex")
    pf = paper.split(r"\label{eq:pf}")[1].split(r"\end{array}")[0].split(r"\hline")[1]
    table = [ints(x)[1:] for x in pf.strip().splitlines()]
    frame = paper.split(r"\label{eq:graph}")[1].split(r"\end{array}")[0].split(r"\hline")[1]
    graph = [ints(x) for x in frame.strip().splitlines()]
    for side, r in enumerate([pair.A, pair.C]):
        left = [[r[0][3], 0, 0, 0], [0, r[1][2], r[1][3], 0],
                [0, -r[2][1], 0, r[2][3]], [r[3][0], 0, r[3][1], r[3][2]]]
        right = [[-r[0][1], -r[0][2]], [r[1][0], 0], [0, r[2][0]], [0, 0]]
        inv = ast.literal_eval(solve[side])
        assert octic.mul(inv, left, p) == octic.ident(4)
        a, b = [list(x) for x in zip(*octic.mul(inv, right, p))]
        for name, col in (("a", a), ("d", b)):
            s = data.split("def "+name+" (s : Bool)")[1].split("\n\n")[0]
            assert ints(s.split("then")[1].split("else")[1-side]) == col
        z, u, v, w = a
        zz, uu, vv, ww = b
        coeff = [(zz*uu-vv) % p, (ww-v+zz*u+z*uu) % p, (w+z*u) % p]
        assert table[side] == [1, 0]+a+[0, 1]+b+coeff[:1]+[2]+coeff[1:]
        roots = [x for x in range(p) if (coeff[0]*x*x+coeff[1]*x+coeff[2]) % p == 0]
        assert roots == ([66, 71] if side else [])
        frames = layers.pencil(r, p, p, bool(side))
        for j, (x, f) in enumerate(zip(roots, frames, strict=True)):
            slopes = []
            for row, image in zip(f, octic.mul(r, f, p), strict=True):
                k = int(not row[0])
                slopes.append(image[k]*pow(row[k], -1, p) % p)
            assert graph[j] == [x]+flat(f[2:])+slopes
            remove = source("LayerAvoid").split("if b then")[1].split("\n\n")[0]
            bad = {t for t in range(p) if any((a+b*t) % p == 0 for a, b in f)}
            assert bad == set(ints(remove.split("else")[1-j])) and len(bad) == 3
    print("Layer tables: both pencils, modular inverses, lifted charts and exceptional residues")


if __name__ == "__main__":
    twins()
    layers_check()
