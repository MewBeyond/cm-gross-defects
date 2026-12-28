"""Small Schubert problems and the multiplicity of a marked two-plane.

The incidence test starts from coefficient lines over the residue field.
The second test starts from a prescribed frame over the integers. It
compares the marked conditions with the full decomposition subgroups.
These linear models make no assertion of arithmetic realization.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

from detection import coin, dot
from invariants import matrank
from layers import factors, valuation
from octic import det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def gram(u, v, rows):
    b = len(u)-4
    return det([[0 if i == j else det(rows[:b]+[u[i], v[i], u[j], v[j]])
                 for i in range(b, b+4)] for j in range(b, b+4)])


def jacobian(rows, companion):
    d = len(rows)
    # At the first two columns. Slopes for the last four blocks are variables.
    A = []
    for i, r in enumerate(rows):
        assert r[0] == r[1] == 0
        for j in range(2):
            row = [0]*(2*d)
            row[j*(d-2):(j+1)*(d-2)] = r[2:]
            if i >= d-4:
                row[d+i] = companion[i][j]
            A.append(row)
    return det(A)


def lattice(p, n):
    """Projective pairs, including the second chart."""
    q = p**n
    return [(1, t) for t in range(q)]+[(t, 1) for t in range(0, q, p)]


def kernel(A, p):
    B = [r[:] for r in A]
    pivot = []
    for j in range(len(A[0])):
        k = len(pivot)
        i = next((i for i in range(k, len(B)) if B[i][j] % p), None)
        if i is None:
            continue
        B[i], B[k] = B[k], B[i]
        v = pow(B[k][j], -1, p)
        B[k] = [x*v % p for x in B[k]]
        for i in range(len(B)):
            if i != k:
                v = B[i][j]
                B[i] = [(x-v*y) % p for x, y in zip(B[i], B[k])]
        pivot.append(j)
    out = []
    for j in range(len(A[0])):
        if j not in pivot:
            x = [0]*len(A[0])
            x[j] = 1
            for i, k in enumerate(pivot):
                x[k] = -B[i][j] % p
            assert all(dot(r, x) % p == 0 for r in A)
            out.append(x)
    return out


def residue():
    rng = Random(84980)
    c = Counter()
    systems = tests = planes = singular = 0
    for p, runs in [(3, 15), (5, 9), (7, 3)]:
        pairs = lattice(p, 1)
        def random_rows():
            return [[rng.randrange(p) for _ in range(5)] for _ in range(5)]
        for _ in range(runs):
            systems += 1
            u, v = random_rows(), random_rows()
            all_rows = [[[((s*x+t*y) % p) for x, y in zip(a, b)] for s, t in pairs]
                        for a, b in zip(u, v)]
            for row in all_rows[0]:
                disc = gram(u, v, [row]) % p
                c[pow(disc, (p-1)//2, p) if disc else 0] += 1
                if not disc:
                    singular += 1
                    continue
                found = 0
                for rest in product(*all_rows[1:]):
                    A = [row]+list(rest)
                    tests += 1
                    if matrank(A, p) == 5:
                        continue
                    ker = kernel(A, p)
                    if len(ker) < 2:
                        continue
                    assert len(ker) == 2
                    # The last four lines are unique. The base line is prescribed.
                    assert all(any(dot(r, w) % p for r in (a, b) for w in ker)
                               for a, b in zip(u[1:], v[1:]))
                    found += 1
                assert found == 2*int(pow(disc, (p-1)//2, p) == 1)
                planes += found
    assert singular and planes and tests
    print("Residue systems", systems, "tuples", tests, "regular planes", planes,
          "singular base points excluded", singular, "base points", sum(c.values()))


def draw(rng, p, d, z, force):
    # Prescribe depths, including depths of the entire block on the plane.
    while True:
        ex = [rng.randrange(1, 4) if i < z else 0 for i in range(d)]
        ey = [rng.randrange(e+1) if e else rng.randrange(2) for e in ex]
        u = [[p**e, (1+rng.randrange(p-1))*p**f]+[rng.randrange(p**2) for _ in range(d-2)]
             for e, f in zip(ex, ey)]
        slope = [(1+rng.randrange(p-1))*p**rng.randrange(4) if i < z else 1+rng.randrange(p-1)
                 for i in range(d)]
        rows = [[0, 0]+[rng.randrange(p**2) for _ in range(d-3)]
                +[rng.randrange(p**2)*p**force] for _ in range(d)]
        v = [[x+s*y for x, y in zip(a, b)] for a, s, b in zip(rows, slope, u)]
        if matrank(u, p) < d or matrank(v, p) < d or z and matrank(rows[:z], p) < z:
            continue
        delta = gram(u, v, rows)
        if not delta:
            continue
        assert delta == jacobian(rows, u)**2
        vals = factors([row[2:] for row in rows], p, 15)
        tau = sum(vals)
        if tau > 4:
            continue
        assert 4*tau <= valuation(delta, p, 40)
        return u, v, rows, vals


def marked():
    rng = Random(20017)
    cases = positive = weights = offsets = taupos = 0
    hist = Counter()
    for p, d in [(3, 5), (5, 7), (7, 9), (101, 9)]:
        for k in range(72):
            z = k % 3
            u, v, rows, vals = draw(rng, p, d, z, k % 4)
            taupos += int(bool(vals))
            ex = [valuation(row[0], p, 20) for row in u]
            eb = [min(valuation(x, p, 20) for x in row[:2]) for row in u]
            ef = [min(valuation(x, p, 20) for x in row[:2]) for row in v]
            h = max(x-y for x, y in zip(ex, eb))
            j = max(0, max(x-y for x, y in zip(ex, ef)))
            hist[h, j] += 1
            n = sum(vals)+max(ex)+1
            groups = [[[s]+a, [0]+b] for a, b in zip(u, v) for s in (-1, 1)]
            for L in sorted({0, 1, 3, h, max(0, h-1)}):
                for a in range(min(3, L)+1):
                    plus = 0 if a == L else p**(n+a)
                    actual = coin(p, n+L, [0]*(d+1), groups, [plus, 1]+[0]*(d-1), 0)
                    expected = L >= h and a >= j
                    assert bool(actual and actual[0] >= n) == expected
                    if expected:
                        assert [min(x, n) for x in actual] == [n]+list(reversed(vals))
                        positive += 1
                    cases += 1
            # Count extra digits for the marked line prescriptions by enumeration.
            if p <= 7 and z and max(ex) <= 2:
                piv = next(c for c in combinations(range(2, d), z)
                           if det([[row[j] for j in c] for row in rows[:z]]) % p)
                t = p**max(ex)
                count = 0
                target = [rng.randrange(t) for _ in range(z)]
                for w in product(range(t), repeat=z):
                    offsets += 1
                    if all((dot([row[j] for j in piv], w)-b) % p**e == 0
                           for row, b, e in zip(rows, target, ex)):
                        count += 1
                assert count*p**sum(ex) == t**z
                weights += 1
    assert all(hist[h, j] for h in range(4) for j in range(h+1))
    print("Integral Jacobians", sum(hist.values()), "positive minor valuation", taupos,
          "marked groups", cases, "large", positive)
    print("Extra digit weights", weights, "offsets", offsets, "distinct thresholds", len(hist))


if __name__ == "__main__":
    residue()
    marked()
