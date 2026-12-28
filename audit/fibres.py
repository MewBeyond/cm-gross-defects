"""Independent local check of the directions in fibres53.json.

Rows are in lexicographic order of the silent sets. The first list of
each row has one signed integer per closed point. Positive means split,
negative means nonsplit, and the absolute value is the residue degree.
The second list gives all rational projective parameters in that row.
Each parameter uses the ordered free coordinates of the active kernel.
"""

from collections import Counter
from itertools import combinations
from math import comb, lcm
from pathlib import Path
import json

import descent as D
from normal import regulator

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P = 2526299
SLOTS = range(13)
PAIRS = list(combinations(range(4), 2))


def pf(b):
    return (b[0] * b[5] - b[1] * b[4] + b[2] * b[3]) % P


def alternating(u, v):
    return [(u[i] * v[j] - u[j] * v[i]) % P for i, j in PAIRS]


def horizontal(r, x, s):
    y = D.mv(r, x)
    assert not any(y[s:])
    return [[(x[i] * r[i][j] - int(i == j) * y[i]) % P for j in SLOTS] for i in range(s)]


def point(r, s, x, variations):
    assert all(x[:s])
    A = horizontal(r, x, s)
    eye = D.eye(13)
    assert len(D.kernel(A)) == 5
    assert len(D.kernel(A + eye[s:] + r[s:])) == 1
    # Normalize a basis by the first active coordinate instead of
    # the one used in the elimination.
    h = D.kernel(A + [eye[0]])
    assert len(h) == 4
    ah = D.tr(h)
    u, v = ah[s:], D.mul(r[s:], ah)
    L = [alternating(a, b) for a, b in zip(u, v)]
    b, c = D.kernel(L)
    linear = (pf([x + y for x, y in zip(b, c)]) - pf(b) - pf(c)) % P
    delta = (linear * linear - 4 * pf(b) * pf(c)) % P
    assert delta != 0
    if s == 9:
        # Differentiate the rank-eight condition on the horizontal rows.
        (ell,) = D.kernel(D.tr(A))
        J = [D.mv(h, D.mv(D.tr(horizontal(r, y, s)), ell)) for y in variations]
    else:
        assert s == 8
        # Differentiate the restricted alternating forms, modulo the four
        # rows which already have pivots.
        (ell,) = D.kernel(D.tr(L))
        J = []
        for y in variations:
            B = horizontal(r, y, s)
            target = D.rem([[-z for z in row] for row in D.mul(B, ah)])
            solved, piv = D.rowreduce([a + b for a, b in zip(A, target)], 13)
            lift = [[0] * 4 for i in SLOTS]
            for i, j in enumerate(piv):
                lift[j] = solved[i][13:]
            assert D.mul(A, lift) == target
            du, dv = lift[s:], D.mul(r[s:], lift)
            dL = []
            for a, z, da, dz in zip(u, v, du, dv):
                dL.append([(e + f) % P for e, f in zip(alternating(da, z), alternating(a, dz))])
            J.append(D.mv([b, c], D.mv(D.tr(dL), ell)))
    assert len(J) == len(J[0]) == len(variations)
    assert not D.kernel(J)
    return 1 if pow(delta, (P - 1) // 2, P) == 1 else -1


def isolated(R, size, rows):
    counts = Counter()
    for Z, (signed, points) in zip(combinations(SLOTS, size), rows, strict=True):
        active = [i for i in SLOTS if i not in Z]
        s = len(active)
        order = active + list(Z)
        r = [[R[i][j] for j in order] for i in order]
        X = D.kernel([u[:s] for u in r[s:]])
        assert len(X) == s - size
        assert sum(map(abs, signed)) == {4: 70, 5: 165}[size]
        assert all(t and type(t) is int for t in signed)
        assert signed == sorted(signed, key=lambda t: (abs(t), -t))
        assert len({tuple(v) for v in points}) == len(points)
        variations = (
            X[1:] if size == 4 else D.rem([[y - a for a, y in zip(X[0], v)] for v in X[1:]])
        )
        check = Counter()
        for coords in points:
            assert all(0 <= x < P for x in coords)
            assert (coords[0] if size == 4 else sum(coords) % P) == 1
            x = D.mv(D.tr(X), coords) + [0] * size
            check[point(r, s, x, [v + [0] * size for v in variations])] += 1
        assert check == Counter(t for t in signed if abs(t) == 1)
        counts.update(signed)
    return counts


def difference(b, f):
    return (
        sum(e * n for e, n in b.items() if f % e == 0 and f % (2 * e))
        + 299 * int(f % 2 != 0 and f % 3 != 0)
        + 369 * int(f % 5 != 0)
    )


def degrees():
    assert 8 * 7 // 2 - 8 + 1 == 21
    assert 3 * (49 - 8) + 2 * 21 == 165
    assert 22 == 3 * 7 + 1 and comb(24, 2) - 63 == 165 + 8 * 6
    assert comb(8, 4) == 70
    assert sum(comb(13, i) * b for i, b in [(4, 70), (5, 165), (6, 1)]) == 264121
    assert sum(comb(13, i) * b for i, b in [(4, 140), (5, 330), (6, 5)]) == 533390
    assert comb(9, 4) * 5 - 8 * comb(8, 4) == 70
    assert 7 * comb(4, 2) == 42 and 3 * comb(5, 2) == 30


def verify():
    degrees()
    R = regulator(53)
    data = json.loads(Path(__file__).with_name("fibres53.json").read_text())
    rows = [isolated(R, size, data[str(size)]) for size in (4, 5)]
    assert [(v[1], v[-1]) for v in rows] == [(353, 367), (617, 651)]
    assert [sum(v.values()) for v in rows] == [3443, 7349]
    C = rows[0] + rows[1]
    b = {-t: n for t, n in C.items() if t < 0}
    assert sum(abs(t) * n for t, n in C.items()) == 264121 - 1716
    assert difference(b, 1) == 1686 and 1686 + 2018 == 3704
    assert 2 * C[1] + 1661 == 3601
    assert 2 * C[1] + 2 * C[-1] + 8580 == 12556
    print("checked rational directions", [(v[1], v[-1]) for v in rows])
    print("geometric directions and flags", 264121, 533390)
    return b


def schedule(b):
    assert all(b[1 << a] > 0 for a in range(8)) and max(b) == 165
    # The exact least period via the divisibility-indicator expansion.
    c = Counter({1: 668, 2: -299, 3: -299, 6: 299, 5: -369})
    for e, n in b.items():
        c[e] += e * n
        c[2 * e] -= e * n
    assert lcm(*(e for e, n in c.items() if n)) == 2 * lcm(*range(1, 166))
    for f in range(1, 2001):
        value = sum(n for e, n in c.items() if f % e == 0)
        assert value == difference(b, f)
        assert bool(value) == bool(f % 1280)

    def val(e):
        return (e & -e).bit_length() - 1

    best = []
    for a in range(9):
        for r in (1, 3):
            for s in (1, 5):
                relevant = [e for e in b if val(e) == a and (r == 3 or e % 3) and (s == 5 or e % 5)]
                f = lcm((2**a) * r * s, *relevant)
                best.append(difference(b, f))
    assert max(best) == 67497
    assert [difference(b, k) for k in (1, 2, 3, 4, 5, 6, 10, 15, 30, 128, 256, 1280)] == [
        1686,
        1405,
        2437,
        1353,
        2392,
        2257,
        2116,
        4148,
        4018,
        753,
        369,
        0,
    ]
    print("least vanishing residue degree, maximum difference", 1280, max(best))


if __name__ == "__main__":
    schedule(verify())
