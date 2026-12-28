"""Multiplicity tests with square and rectangular projection matrices.

On four real representations construct the projected coordinate vectors
directly. Compare the compressed system with the small rational matrix,
check the residues of its trace and specialize to a strict rank drop.
"""
from collections import Counter
from itertools import permutations, product
from random import Random
import descent as D

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

p = 1000000007
D.p = p


def projections():
    # Simultaneous shifts and signs on two and four coordinates.
    for n in (2, 4):
        yield [[[(-1)**((j & b).bit_count()) if i == (j ^ a) else 0 for j in range(n)]
                for i in range(n)] for a in range(n) for b in range(n)]
    # Three-dimensional constituent of the regular tetrahedral action.
    yield [[[signs[i] if (j+a) % 3 == i else 0 for j in range(3)] for i in range(3)]
           for a in range(3) for u, v in product((1, -1), repeat=2) for signs in [(u, v, u*v)]]
    # A fixed ordered pair of basis vectors in the signed group of degree three.
    yield [[[int(j == i), s*int(k == i)] for i in range(3)]
           for j, k in permutations(range(3), 2) for s in (1, -1)]


def flatten(X):
    return sum(X, [])


def lin(P, c):
    return [[sum(y*z for y, z in zip(col, c, strict=True)) for col in zip(*rows)]
            for rows in zip(*P)]


def matrix(v, w):
    return [[x*y % p for y in w] for x in v]


def rank(M):
    return len(D.rowreduce(M)[1])


def dot(v, w):
    return sum(u*z for u, z in zip(v, w, strict=True))


def example(P, large, rng, counters):
    d, n, m = len(P), len(P[0]), len(P[0][0])
    t = d//n
    tr = D.tr
    # P_i are scaled by sqrt(t). Recover X integrally after the same scaling.
    x = [dot(flatten(large), flatten(Q)) for Q in P]
    X = lin(P, x)
    assert X == [[t*v for v in row] for row in large]
    r = rank(large)
    if not r:
        return
    counters[n, m, r] += 1
    XX = D.mul(X, tr(X))
    factors = [D.mul(X, tr(Q)) for Q in P]
    assert all(D.mul(M, tr(M)) == XX for M in factors)
    classes = {}
    for i, F in enumerate(factors):
        first = next(z for z in flatten(F) if z)
        sign = 1 if first <= p//2 else -1
        key = tuple(sign*z % p for z in flatten(F))
        classes.setdefault(key, []).append((i, sign))
    assert D.rem(XX) == D.rem(lin([tr([list(key[i:i+n]) for i in range(0, n*n, n)])
                                        for key in classes],
                                       [sum(x[i]*s for i, s in L) for L in classes.values()]))
    for key, L in classes.items():
        Q = [list(key[i:i+n]) for i in range(0, n*n, n)]
        weight = sum(s*x[i] for i, s in L)
        if not weight:
            continue
        M = lin([D.mul(P[i], tr(P[i])) for i, _ in L], [s*x[i] for i, s in L])
        assert D.mul(Q, M) == D.rem([[weight*g for g in row] for row in Q])
        assert sum(M[i][i] for i in range(n)) % p == m*weight % p
        if r < m:
            assert any(any(D.mv(M, v)) for v in D.kernel(Q))
        else:
            i, s = L[0]
            assert all(P[j] == [[s*u*z for z in row] for row in P[i]] for j, u in L)
        break
    else:
        raise AssertionError("missing class of nonzero weight")

    def vec():
        return [rng.randrange(p) for _ in range(n)]

    for _ in range(6):
        q, f = vec(), vec()
        cols = [D.mv(tr(A), q) for A in P]
        rows = [D.mv(tr(A), f) for A in P]
        T = [[dot(a, b) % p for b in rows] for a in cols]
        y = D.mv(T, x)
        assert y == [dot(f, D.mv(F, q)) % p for F in factors]
        if not all(y):
            continue
        B = D.rem(lin([matrix(u, v) for u, v in zip(cols, rows)],
                      [a*pow(b, -1, p) % p for a, b in zip(x, y)]))
        big = [[z*x[i]-int(i == j)*y[i] for j, z in enumerate(row)]
               for i, row in enumerate(T)]
        small = [[z-int(i == j) for j, z in enumerate(row)] for i, row in enumerate(B)]
        w = d-rank(big)
        assert w == m-rank(small) and w >= 1
        if w < m:
            return
    raise AssertionError("strict test failed")


def verify():
    counts = Counter()
    rng = Random(783423)
    for P in projections():
        n, m, d = len(P[0]), len(P[0][0]), len(P)
        rows = [flatten(F) for F in P]
        assert all(D.mul(D.tr(Q), Q) == D.eye(m) for Q in P)
        assert D.mul(D.tr(rows), rows) == [[(d//n)*v for v in row] for row in D.eye(n*m)]
        for k in range(1, m+1):
            for _ in range(60):
                X = [[0]*m for _ in range(n)]
                for _ in range(k):
                    v, w = [[rng.randrange(-3, 4) for _ in range(r)] for r in (n, m)]
                    X = [[a+v[i]*w[j] for j, a in enumerate(row)] for i, row in enumerate(X)]
                example(P, X, rng, counts)
        for i in range(n):
            for j in range(m):
                X = [[int(a == i and b == j) for b in range(m)] for a in range(n)]
                example(P, X, rng, counts)
    assert len(counts) == 11
    print("Strict multiplicities", sum(counts.values()), sorted(counts.items()))


if __name__ == "__main__":
    verify()
