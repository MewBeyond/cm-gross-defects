"""Test the printed tables in the class group, density and partner calculations."""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations
import re

import analytic
import classbound
import classgroups
import density
import octic
import partner
from agreement import read, ints, flat

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def rows(text, label):
    s = text.split(r"\label{eq:"+label+"}")[1].split(r"\end{array}")[0]
    body = s.split(r"\hline", 1)[1].replace(r"\hline", "")
    return [row.replace(" ", "").split("&") for row in body.splitlines() if row.strip()]


def certificates():
    source = read("paper/class.tex")
    t = source.split(r"\begin{array}{rrl@{\qquad}rrl}")[1].split(r"\end{array}")[0]
    blocks = re.findall(r"(\d+)&(\d+)&\((.*?)\)", t)
    assert len(blocks) == 11
    assert {(int(q), int(x)): ints(a) for q, x, a in blocks} == classbound.GENERATORS
    assert ",".join(map(str, classbound.NINE)) in source
    assert "3589-2111" in source and classgroups.SMALL == [3589, -2111, 360, -19]
    for side in (0, 1):
        values = []
        for row in rows(source, "bits"):
            q, t, y, word = row[4*side:4*side+4]
            values.append((int(q), int(t), int(y), word.rstrip("\\")))
        assert values == classgroups.CHECKS[side]
    for i, (row, datum) in enumerate(zip(rows(source, "qcert"), classgroups.FOUR, strict=True)):
        assert row[0] == "K_"+str(i+1)
        assert ints(" ".join(row[1:])) == flat(datum)

    rel = rows(source, "pcert")
    assert len(rel) == 6
    for i, row in enumerate(rel):
        j, pos = divmod(i, 3)
        assert row[0] == ("K_"+str(j+1) if not pos else "")
        assert ints(" ".join(row[1:])) == [pos+2]+flat(classgroups.RELATIONS[j][pos])

    assert analytic.N == 7**6 and analytic.J == 16 and analytic.D == 10**32
    assert analytic.CONDUCTOR**2 == 337657*4**4*97
    for token in ("91568", "7^{35}", "13^{2J}", "6545", "10217",
                  "768.000006", "768.000007", "403}{100", "N_0=7^6", "J=16"):
        assert token in source
    print("Quartic table, two bit matrices, eight ideal certificates and Mellin constants")


def density_tables():
    source = read("paper/density.tex")
    assert [ints(" ".join(r)) for r in rows(source, "419")] == [
        flat(d) for d in density.DATA]
    printed = {}
    for shape, number, left, right in rows(source, "densitytable"):
        lengths = []
        for t, count in re.findall(r"([1-8])(?:\^([1-8]))?", shape):
            lengths.extend([int(t)]*int(count or 1))
        assert sum(lengths) == 8
        printed[tuple(lengths), int(left), int(right.rstrip("\\"))] = int(number)

    table = Counter()
    vec = set(density.V)
    for f, a, b in density.signed():
        image = density.image(f, a)
        n = sum(density.mat(v) in image for v in vec)
        shape = tuple(sorted(map(len, density.cycles(f, a))))
        table[shape, len(density.image(f, b)), n] += 1
    assert table == printed
    z = sum((b-a)*n for (_, a, b), n in printed.items())
    assert Q(z, 48*81) == Q(23, 243) and r"\frac{23}{243}" in source
    assert printed[(1,)*8, 1, 9] == 1 and "8/81" in source
    print("Four certificates at 419 and all seven Frobenius types")


def partners():
    text = read("paper/partner.tex")
    matrix = re.findall(r"\\begin\{pmatrix\}(.*?)\\end\{pmatrix\}", text)
    tab = text.split(r"\hline")[1].split(r"\end{tabular}")[0]
    vectors = []
    for j, p in enumerate((509, 1619)):
        units, r = partner.tables(p, 1)
        pairs = [[a, b] for a, b in zip(octic.ident(4), r)]
        minors = [octic.det(A+B) % p for A, B in combinations(pairs, 2)]
        t, d = octic.chart(r, p)
        assert ints(matrix[j]) == flat(t)
        root = min(x for x in range(p) if x*x % p == d)
        vectors.append([p, octic.det([v[:3] for v in units]) % p, octic.det(r) % p]
                       + minors + [d, root])
        s = partner.transform(p, 1)
        original = octic.logs(p, 1)[1]
        if p == 1619:
            crosses = [octic.det([v+w for v, w in zip(x, octic.mul(s, y, p))]) % p
                       for x in partner.planes(original, p) for y in partner.planes(r, p)]
            assert ",".join(map(str, crosses)) in text
    assert ints(tab) == flat(vectors)
    assert all(",".join(map(str, u)) in text for u in partner.UNITS)
    print("Partner units, two determinant rows, both chart matrices and cross determinants")


if __name__ == "__main__":
    certificates()
    density_tables()
    partners()
