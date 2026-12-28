"""Five specified fields of logarithms, 1,024 complete splitting calculations.

All computations are over the integers or finite fields. The script
derives the regulator for each prime from 5 elements of norm p^5 and
checks two independent descriptions of each set of four local lines.
"""
from itertools import combinations, combinations_with_replacement, permutations, product
from pathlib import Path
from math import factorial
import json

import descent as D
import octic as O
from normal import period_data

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

I = range(5)
FIXED = dict(d=5, n=1451, q=11, a=[-4, -5, -7, -7, -6], b=[1, 1, 1, 0, 0])
DATA = json.loads(Path(__file__).with_name("periods11.json").read_text())


def bound():
    # Use pi > 3.14. Bound the number of ideals by allowing maximal
    # splitting over the real quintic, even at 2, 3 and 11.
    B = 680
    assert (400**5*factorial(10))**2 * 11**8*1451 < (B*314**5*10**10)**2
    a = [0]*B
    a[1] = 1
    for l in range(2, B):
        if not D.prime(l):
            continue
        if l == 11:
            q, e = l, 1
        elif l % 11 in (1, 10):
            q, e = l, 5
        else:
            q, e = l**5, 1
        for _ in range(2*e):
            for j in range(1, (B-1)//q+1):
                a[j*q] += a[j]
    assert sum(a) == 349 < min(v["p"] for v in DATA)
    print("Upper bound for the class number", sum(a))


def det2(v, w):
    return (v[0]*w[1]-v[1]*w[0]) % D.p


def wedge(M, x):
    y = D.mv(M, x)
    return [[(x[i]*z-int(i == j)*y[i]) % D.p for j, z in enumerate(row)]
            for i, row in enumerate(M)]


def four(A):
    p = D.p
    t, discr = O.chart(A, p)
    assert discr
    # Compute the binary quadratic in the bivector pencil.
    pairs = list(combinations(range(4), 2))
    mat = [[A[i][v] if i == u else -A[i][u] if i == v else 0 for u, v in pairs]
           for i in range(4)]
    u, v = D.kernel(mat)

    def pf(x):
        return x[0]*x[5]-x[1]*x[4]+x[2]*x[3]

    b = pf([x+y for x, y in zip(u, v)])-pf(u)-pf(v)
    d = (b*b-4*pf(u)*pf(v)) % p
    assert pow(d*discr, (p-1)//2, p) == 1
    return discr


def labels(M):
    p = D.p
    ds = [four([[M[j][k] for k in I if k != i] for j in I if j != i]) for i in I]
    return sum(1 << i for i, v in enumerate(ds) if pow(v, (p-1)//2, p) == 1), ds


def add_term(F, t, c):
    F[t] = (F.get(t, 0)+c) % D.p


def perm_sign(u):
    return (-1)**sum(i > j for i, j in combinations(u, 2))


def cubic(M, i):
    """Cofactors in a basis adapted to the plane ker L_i."""
    H = [D.eye(5)[i], M[i]]
    B = D.kernel(H)
    assert len(B) == 3
    for v in D.eye(5):
        if len(D.rowreduce(B+[v])[1]) > len(B):
            B.append(v)
    assert len(B) == 5
    rows = [D.mul(wedge(M, x), D.tr(B)) for x in B[:3]]
    F = None
    for r in range(3):
        J, S = [j for j in I if j != i], [j for j in I if j != r]
        cf = {}
        for perm in permutations(S):
            terms = {(): (-1)**r * perm_sign(perm)}
            for u, v in zip(J, perm):
                t = {}
                for a, c in terms.items():
                    for b, row in enumerate(rows):
                        add_term(t, tuple(sorted(a+(b,))), c*row[u][v])
                terms = t
            for a, c in terms.items():
                add_term(cf, a, c)
        assert all(r in a or not c for a, c in cf.items())
        g = {a[:a.index(r)]+a[a.index(r)+1:]: c for a, c in cf.items() if c}
        if F is None:
            F = g
        assert F == g
    assert F
    # The partials times all quadratics span degree four. Thus no
    # singularity exists over the algebraic closure.
    J = list(combinations_with_replacement(range(3), 4))
    T = []
    for j in range(3):
        for v in combinations_with_replacement(range(3), 2):
            terms = {}
            for a, c in F.items():
                for k, t in enumerate(a):
                    if t == j:
                        add_term(terms, tuple(sorted(v+a[:k]+a[k+1:])), c)
            T.append([terms.get(y, 0) for y in J])
    assert len(D.rowreduce(T)[1]) == 15
    return B[:3], F


def sections(M):
    # Pair intersections and their rulings. Test all ten points,
    # the ten distinct parameter values and all five image lines.
    H = [[e, t] for e, t in zip(D.eye(5), M)]
    hits = []
    for i, j in combinations(I, 2):
        x, = D.kernel(H[i]+H[j])
        assert [k for k in I if not any(D.mv(H[k], x))] == [i, j]
        U = D.kernel(wedge(M, x))
        assert len(U) == 2
        A = [D.mul(h, D.tr(U)) for h in H]
        assert all(not det2(*h) and all(any(row) for row in h) for h in A)
        hits.append(D.rowreduce(U)[0])
    assert len(set(tuple(sum(h, [])) for h in hits)) == 10
    return hits


def disjoint(M):
    H = [[e, t] for e, t in zip(D.eye(5), M)]
    for i, j in combinations(I, 2):
        for a, b in product(range(2), repeat=2):
            T = D.kernel([H[i][a], H[j][b]])
            assert len(T) == 3
            P = [D.tr(D.mul(H[k], D.tr(T))) for k in I if k not in (i, j)]
            assert O.det([[det2(u, v) for u, v in combinations(J, 2)] for J in P]) % D.p


def regulator(k):
    v = DATA[k]
    assert v["mask"] == k
    M, vdet = period_data({**FIXED, **v})
    assert vdet == 16
    return M


def branch(F, X):
    # Project the cubic from X on the curve. Discard the known point
    # with multiplicity one, leaving a binary quadratic on each line.
    p = D.p
    Y, Z = next((a, b) for a, b in combinations(D.eye(3), 2) if O.det([X, a, b]) % p)
    A = [0]*4
    B = [0]*4
    C = [0]*4
    coords = [X, Y, Z]
    for t, v in F.items():
        for s in product(range(3), repeat=3):
            u = v
            for a, b in zip(s, t):
                u *= coords[a][b]
            k = s.count(0)
            if k == 3:
                A[3] += u
            else:
                [C, B, A][k][s.count(2)] += u
    assert A[3] % p == 0
    A[3] = 0
    disc = [sum(B[i]*B[j]-4*A[i]*C[j] for i in range(4)
                for j in range(4) if i+j == k) % p for k in range(5)]
    return disc


def count(M, i):
    p = D.p
    T, F = cubic(M, i)
    j = (i+1) % 5
    X, = D.kernel(D.mul([D.eye(5)[j], M[j]], D.tr(T)))
    a = branch(F, X)
    # The partial derivatives of the binary quartic have no common root.
    L = [k*a[k] for k in range(1, 5)]
    R = [(4-k)*a[k] for k in range(4)]
    assert O.det([[0]*k+f+[0]*(2-k) for f in (L, R) for k in range(3)]) % p
    squares = bytearray(p)
    for v in range(1, (p+1)//2):
        squares[v*v % p] = 2
    squares[0] = 1
    c, b, u, v, w = a
    h = squares[w]
    for t in range(p):
        h += squares[((((w*t+v)*t+u)*t+b)*t+c) % p]
    assert (p+1-h)**2 <= 4*p
    return h


def sample(M):
    p = D.p
    m = count(M, 0)
    assert m == count(M, 2)
    print("p, number of rulings, positive directions modulo p", p, m, (p-4)*m+10)


def verify():
    bound()
    assert len({x["p"] for x in DATA}) == len(DATA) == 1024
    assert (min(x["p"] for x in DATA), max(x["p"] for x in DATA)) == (617, 39850427)
    cert = set()
    for k in range(1024):
        M = regulator(k)
        assert D.p == DATA[k]["p"]
        bit, ds = labels(M)
        inv = D.solve(M, D.eye(5))
        h, hs = labels(inv)
        assert bit+32*h == k
        cert.add((bit, h))
        wedge_rows = [[M[i][v] if i == u else -M[i][u] if i == v else 0
                       for u, v in combinations(I, 2)] for i in I]
        assert len(D.rowreduce(wedge_rows)[1]) == 5
        sections(M)
        disjoint(M)
        for i in I:
            cubic(M, i)
        if D.p < 80000 or k in (0, 31, 32, 992, 1023):
            print(k, D.p, bit, h, O.det(M) % D.p, *ds, *hs)
        if D.p < 80000 or k in (0, 31, 992, 1023):
            sample(M)
    assert cert == set(product(range(32), repeat=2))
    print("All ordered pairs of subsets", len(cert), "smooth plane cubics", 5*len(cert))


if __name__ == "__main__":
    verify()
