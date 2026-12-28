"""Two Fourier transforms, coordinate products and joint recovery.

The finite-field calculations test the algebra, including repeated
kernels. The characteristic-zero number field applications use Log.
"""
from itertools import combinations, combinations_with_replacement, product
from math import comb, gcd, prod
from random import Random

import descent as D

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def cycles():
    rnd = Random(28101)
    total = sparse = zeros = boundary = 0
    for d in range(2, 15):
        p = D.p = next(q for q in range(1+2*d*100000, 2*d*101000, 2*d) if D.prime(q))
        a = next(h for x in range(2, p)
                 if (h := pow(x, (p-1)//(2*d), p)) and
                 len({pow(h, j, p) for j in range(2*d)}) == 2*d)
        for neg in (0, 1):
            F = [[pow(a, i*(2*j+neg), p) for j in range(d)] for i in range(d)]
            H = D.solve(F, D.eye(d))
            for j, v in enumerate(D.tr(F)):
                assert v[1:]+[(-1)**neg % p] == [pow(a, 2*j+neg, p)*x % p for x in v]
            for r in range(1, d+1):
                for k in range(10):
                    J = rnd.sample(range(d), r)
                    if not D.prime(d):
                        h = rnd.choice([h for h in range(d) if gcd(h, d) == 1])
                        J = [(J[0]+i*h) % d for i in range(r)]
                    U = [[row[j] for j in J] for row in F]
                    V = [H[j] for j in J]
                    assert D.mul(V, U) == D.eye(r)
                    if k % 2 == 0:
                        x = rnd.choice(D.eye(d))
                    else:
                        x = [rnd.randrange(1, p) for _ in range(d)]
                    f = D.mv(V, x)
                    assert all(f)
                    if k < 5:
                        Z = rnd.sample(U, r-1)
                        z = D.kernel(Z)[0] if Z else [1]
                        t = [v*pow(c, -1, p) % p for v, c in zip(z, f)]
                    else:
                        t = [rnd.randrange(p) if rnd.randrange(2) else 0 for _ in range(r)]
                        if not any(t):
                            t[-1] = 1
                    T = D.mul([[a*b for a, b in zip(row, t)] for row in U], V)
                    y = D.mv(T, x)
                    assert y.count(0) < r
                    if k < 5:
                        assert y.count(0) == r-1
                    L = [[v*x[i]-(i == j)*y[i] for j, v in enumerate(row)]
                         for i, row in enumerate(T)]
                    assert not any(D.mv(L, x)) and len(D.kernel(L)) <= r
                    assert D.kernel(L+V) == []
                    total += 1
                    sparse += 0 in t
                    zeros += 0 in y
                    boundary += 0 in x
    print("Signed cycles, sparse parameters, output zeros, directions with zeros",
          total, sparse, zeros, boundary)


def form(rows, mons):
    out = {(): 1}
    for row in rows:
        current = {}
        for a, b in out.items():
            for k, v in enumerate(row):
                t = tuple(sorted(a+(k,)))
                current[t] = (current.get(t, 0)+b*v) % D.p
        out = current
    return [out.get(t, 0) for t in mons]


def parameters(U, N, C):
    """Build recovery operators independently on a monomial basis."""
    d, r, h = len(U), len(U[0]), len(N[0])
    mons = list(combinations_with_replacement(range(h), r))
    m = comb(d-1, r)
    assert m == len(mons)
    # Mix the coordinates in a basis of squarefree products.
    B, R = [], [[] for _ in range(r)]
    choices = list(combinations(range(d), r))
    Random(d*100+r).shuffle(choices)
    for S in choices:
        if len(B) == len(mons):
            break
        row = form([N[i] for i in S], mons)
        if len(D.rowreduce(B+[row])[1]) == len(B):
            continue
        B.append(row)
        vals = [form([C[k] if k == i else N[k] for k in S], mons) for i in S]
        for T, w in zip(R, D.solve([U[i] for i in S], vals), strict=True):
            T.append(w)
    return mons, [D.solve(B, M) for M in R]


def restriction(K, mons):
    """Substitute a basis of the eigenspace into all degree r products."""
    basis = list(combinations_with_replacement(range(len(K)), len(mons[0])))
    rows = D.tr(K)
    return [form([rows[i] for i in t], basis) for t in mons]


def weighted(U, N, C, expect=None):
    d, r, p = len(U), len(U[0]), D.p
    mons, A = parameters(U, N, C)
    seen, solutions = [], {}
    for t in product(range(p), repeat=r):
        z = D.mv(U, t)
        X = [[x-c*y for x, y in zip(a, b)] for a, b, c in zip(C, N, z)]
        K = D.kernel(X)
        if not K:
            continue
        Q = restriction(K, mons)
        for a, M in zip(t, A):
            assert D.mul(M, Q) == D.rem([[a*u for u in row] for row in Q])
        w = comb(len(K)+r-1, r)
        assert len(Q[0]) == w
        seen.extend(D.tr(Q))
        solutions[t] = len(K)
    assert len(seen) <= comb(d-1, r)
    assert not seen or len(D.rowreduce(seen)[1]) == len(seen)
    if expect is not None:
        assert solutions == expect and len(seen) == len(mons)
    return (len(seen), max(solutions.values(), default=0),
            any(D.mul(X, Y) != D.mul(Y, X) for X, Y in combinations(A, 2)))

def polynomial(roots):
    v = [1]
    for a in roots:
        v = [(x-a*y) % D.p for x, y in zip([0]+v, v+[0])]
    return v


def examples():
    p = D.p = 11
    assert D.prime(p)
    rnd = Random(119)
    samples = many = points = high = tried = 0
    for d in range(3, 9):
        for r in range(1, min(4, d)):
            U = [[pow(i, j, p) for j in range(r)] for i in range(d)]
            N = [[pow(i, j, p) for j in range(d-r)] for i in range(d)]
            V = [[v*pow(prod(i-k for k in range(d) if k != i), -1, p) % p
                  for i, v in enumerate(row)] for row in D.tr(U)]
            assert all(not any(row) for row in D.mul(V, N))
            assert len(D.kernel(V)) == d-r
            roots = rnd.sample(range(p), d-1)
            G = polynomial(roots)
            expect = {tuple(-v % p for v in polynomial(S)[:-1]): 1
                      for S in combinations(roots, r)}
            Y = [[pow(i, j+r, p)-(j == d-r-1)*sum(v*i**k for k, v in enumerate(G))
                  for j in range(d-r)] for i in range(d)]
            a = tuple(rnd.randrange(p) for _ in range(r))
            M = [[y*z for y in w] for w, z in zip(N, D.mv(U, a))]
            for k in range(5):
                if k == 0:
                    C, pattern = Y, expect
                elif k == 1:
                    C, pattern = M, {a: d-r}
                else:
                    # Perturb the action away from 1, 2 or 3 fixed columns.
                    C = [[x if j < k-1 else rnd.randrange(p) for j, x in enumerate(row)]
                         for row in M]
                    if k == 2:
                        rnd.shuffle(C)
                    pattern = None
                n, h, s = weighted(U, N, C, pattern)
                samples += 1
                many += s
                points += n
                high += h > 1
                tried += p**r
    assert high and many
    print("Matrices, tuples tested, total weight, repeated kernels, noncommuting",
          samples, tried, points, high, many)


if __name__ == "__main__":
    cycles()
    examples()
