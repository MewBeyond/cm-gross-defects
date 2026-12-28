"""Two-variable sections of the graded relations, using the original wedges.

The tests compare a binary polynomial matrix, the full Jacobi relation
matrix in each degree and the three products of residue conditions. A
nonsplit example checks the need to work over an algebraic closure.
"""
from itertools import combinations, product
import json
from math import prod
from random import Random

from deep import PRIMES, HERE, full_matrix
from geometry import basis, rank, rref, proj
from octic import det
from which import planes

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def nullity(rows, n, p):
    """Sparse elimination. Each row may use a column at most once."""
    pivots = {}
    for entries in rows:
        r = {i: a % p for i, a in entries if a % p}
        while r:
            j = min(r)
            z = r[j]
            if j not in pivots:
                u = pow(z, -1, p)
                pivots[j] = [(k, a*u % p) for k, a in r.items()]
                if len(pivots) == n:
                    return 0
                break
            for k, a in pivots[j]:
                b = (r.get(k, 0)-z*a) % p
                if b:
                    r[k] = b
                else:
                    r.pop(k, None)
    return n-len(pivots)


def pieces(M, p, x, y):
    d = len(M)
    pairs = list(combinations(range(d), 2))
    D = len(pairs)
    ids = {ij: i for i, ij in enumerate(pairs)}
    wedge = []
    for i in range(d):
        row = [(ids[j, i], -M[i][j]) if j < i else (ids[i, j], M[i][j])
               for j in range(d) if j != i]
        wedge.append(row)
    jac = []
    for i, j, k in combinations(range(d), 3):
        u = [(i, (j, k), 1), (j, (i, k), -1), (k, (i, j), 1)]
        row = [(ids[z]+D*b, sign*a[t]) for t, z, sign in u
               for b, a in enumerate((x, y)) if a[t]]
        if row:
            jac.append(row)
    h = []
    for n in range(d-2):
        rows = [[(i+D*t, a) for i, a in r] for t in range(n+1) for r in wedge]
        rows += [[(i+D*t, a) for i, a in r] for t in range(n) for r in jac]
        h.append(nullity(rows, D*(n+1), p))
    return h


def pencil(M, z, p):
    return [[(a*u-(i == j)*sum(c*v for c, v in zip(r, z))) % p
             for j, a in enumerate(r)] for i, (r, u) in enumerate(zip(M, z))]


def syzygies(M, p, x, y):
    d = len(M)
    A, B = pencil(M, x, p), pencil(M, y, p)
    return [[(b == c)*A[i][j]+(b == c+1)*B[i][j]
             for b in range(d-1) for j in range(d)]
            for c in range(d-2) for i in range(d)]


def products(M, p):
    I = range(len(M))
    off = prod(M[i][j] for i in I for j in I if i != j) % p
    det = prod(M[a][b]*M[c][e]-M[a][e]*M[c][b] for a, c in combinations(I, 2)
               for b, e in combinations([x for x in I if x not in (a, c)], 2)) % p
    cycle = prod(M[i][j]*M[j][k]*M[k][i]-M[i][k]*M[k][j]*M[j][i]
                 for i, j, k in combinations(I, 3)) % p
    return off, det, cycle


def delta(M, p, x, y):
    d = len(M)
    L = syzygies(M, p, x, y)
    D = d*(d-1)
    Q = [[(i == b)*x[j]+(i == b+1)*y[j] for b in range(d-1) for j in range(d)]
         for i in range(d)]
    piv = rref(Q, D, p)[1]
    assert len(piv) == d
    assert all(sum(a*b for a, b in zip(u, v)) % p == 0 for u in L for v in Q)
    detQ = det([[row[c] for c in piv] for row in Q])
    detP = det([[a for i, a in enumerate(row) if i not in piv] for row in L])
    return (-1)**sum(piv)*detP*pow(detQ, -1, p) % p


def all_lines(M):
    good = 0
    total = 0
    for x, y in planes(4, 5):
        total += 1
        v = delta(M, 5, x, y)
        assert bool(v) == (pieces(M, 5, x, y) == [2, 0])
        good += bool(v)
    assert good == 5*6*26 == 780 and total == 26*31 == 806
    print("Plane test over F5", good, "successes out of 806")


def weights():
    rng = Random(20261227)
    cases = 0
    for p in (7, 29):
        for d in range(4, 10):
            N = d*(d-3)//2
            assert N+(d-3)*(d-4)//2 == (d-2)*(d-3)
            assert d-2+d-3+d-4 == 3*(d-3)
            assert d-2+(d-2)*(d-3)//2 == (d-1)*(d-2)//2
            for _ in range(4):
                M = [[rng.randrange(p) for i in range(d)] for j in range(d)]
                x, y = ([rng.randrange(p) for i in range(d)] for j in range(2))
                assert rank([x, y], d, p) == 2
                v = delta(M, p, x, y)
                z = [(2*a+3*b) % p for a, b in zip(x, y)]
                t = [(4*a+5*b) % p for a, b in zip(x, y)]
                assert delta(M, p, z, t) == pow(-2, N, p)*v % p
                dims = pieces(M, p, x, y)
                assert bool(v) == (dims[-1] == 0)
                if v:
                    assert dims == [N]+list(reversed(range(d-3)))
                cases += 1
    print("Change of basis, determinant and relation matrix tests", cases)


def extension_test():
    M = [[2, 1, 2, 3], [2, 3, 3, 3], [1, 4, 4, 3], [1, 1, 1, 1]]
    x, y = [1, 4, 2, 0], [3, 3, 0, 1]
    assert all(products(M, 5)) and rank(M, 4, 5) == 4
    assert rank(syzygies(M, 5, x, y), 12, 5) == 6
    assert pieces(M, 5, x, y) == [2, 2]
    assert all(rank(pencil(M, [a*u+b*v for u, v in zip(x, y)], 5), 4, 5) == 3
               for a, b in proj(2, 5))
    # Over F25 take w^2=2. Multiplication by a+bw has rows (a,2b),(b,a).
    bad = []
    for a, b in product(range(5), repeat=2):
        L = pencil(M, [u+a*v for u, v in zip(x, y)], 5)
        R = pencil(M, [b*v for v in y], 5)
        B = [c+[2*t for t in d] for c, d in zip(L, R)] + [d+c for c, d in zip(L, R)]
        if rank(B, 8, 5) < 6:
            bad.append((a, b, rank(B, 8, 5)//2))
    assert bad == [(0, 1, 2), (0, 4, 2)]
    all_lines(M)
    print("Six rational tests and the quadratic pair checked")


def actual():
    expected = [27, 5, 4, 3, 2, 1, 0]
    assert sum(expected) == 42 and 7+6+5 == 18 and sum(expected)-21+7 == 28
    n = 0
    paper = (HERE.parent/"paper"/"residual.tex").read_text("utf8")
    assert "2s\\ge3r" in paper and "p^{28r}" in paper and "p^{18r}" in paper
    for p in PRIMES:
        data = json.loads((HERE/"local"/f"{p}.json").read_text("utf8"))
        M = [[a % p for a in r] for r in full_matrix(data, 2)]
        values = products(M, p)
        assert all(values)
        assert "&".join(map(str, (p,)+values)) in paper
        print(p, *values)
        for x, y in combinations(basis(9), 2):
            assert pieces(M, p, x, y) == expected
            assert rank(syzygies(M, p, x, y), 72, p) == 63
            n += 1
    print("Coordinate planes", n, "graded dimensions", expected)
    assert n == 252


if __name__ == "__main__":
    extension_test()
    weights()
    actual()
