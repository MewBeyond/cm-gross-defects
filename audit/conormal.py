"""Finite-field checks of the conormal and the simple fold at a mark.

Build the full endomorphism from its two frames first. Then derive the
matrix of the original linearized equations by varying entries one
at a time. Only row reduction is shared with the arithmetic computations.
"""
from itertools import combinations
from random import Random
from math import comb
import descent as D

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

P = 1000000007


def rank(A):
    return len(D.rowreduce(A)[1])


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True)) % P


def combine(c, A):
    return D.mv(D.tr(A), c)


def particular(A, B):
    n = len(A[0])
    C, piv = D.rowreduce([a+b for a, b in zip(A, B, strict=True)], n)
    X = [[0]*len(B[0]) for _ in range(n)]
    for j, row in zip(piv, C, strict=True):
        X[j] = row[n:]
    assert D.mul(A, X) == D.rem(B)
    return X


def test(r, excess, mode, rng):
    m = r*(r+1)
    s = m+1+excess
    n = s+m
    I, Z = range(s), range(s, n)

    def random_matrix(a, b):
        return [[rng.randrange(P) for _ in range(b)] for _ in range(a)]

    # Include spaces where two or more active coordinates are equal.
    U = random_matrix(m+1, s)
    if mode:
        for row in U:
            row[m+1:] = [row[0]]*excess
    x = U[0]+[0]*m
    X = random_matrix(n, r)
    Y = random_matrix(n, r+1)
    for i in Z:
        Y[i][0] = -dot(Y[i][1:r], X[i][1:])*pow(X[i][0], -1, P) % P
    # G consists of the first r standard basis vectors.
    H = [y[:r] for y in Y]
    frame = [x]+D.tr(X)
    M = D.mul(D.mul(D.tr(D.kernel(D.tr(Y))), random_matrix(n-r-1, n-r-1)), D.kernel(frame))
    A = [row[:s] for row in M[:s]]
    B = [row[:s] for row in M[s:]]
    assert rank(A) == s-1 and rank(D.mul(B, D.tr(U))) == m
    assert rank(M) == n-r-1 and not any(D.mv(M, x))
    assert not any(map(any, D.mul(M, X))) and not any(map(any, D.mul(D.tr(Y), M)))
    assert rank(Y[:s]) == rank(Y[s:]) == r+1
    J = [[y*z % P for y in Y[i] for z in X[i]] for i in Z]
    assert rank(J) == m-1 and all(dot(Y[i][:r], X[i]) == 0 for i in Z)
    h, = D.kernel(D.tr(J))
    assert all(h)
    # Second derivative in the unique vertical tangent direction.
    tangent = particular(M, [[0]*r for _ in I] +
                          [[h[i-s]*z for z in X[i]] for i in Z])
    assert sum(h[i-s]*dot(H[i], tangent[i]) for i in Z) % P

    v = [-dot(H[i], X[i])*pow(x[i], -1, P) % P for i in I]
    rhs = [-dot(v, D.mv(A, u)) for u in U[1:]]
    BV = D.mul(B, D.tr(U[1:]))
    v += D.tr(D.solve(D.tr(BV), [[y] for y in rhs]))[0]
    T = [[(dot(H[i], X[j])+v[i]*x[j]) % P for j in range(n)] for i in range(n)]
    # Independent tangents using the derivative of each active slope.
    lift = D.mul(D.tr(U[1:]), D.solve(BV, D.eye(m)))
    a = D.mul(A, lift)
    for i in range(n):
        for j in range(n):
            d = dot(H[i], X[j])
            if i < s:
                d -= dot(H[i], X[i])*x[j]*pow(x[i], -1, P)
            elif j < s:
                for u in I:
                    dx = -a[u][i-s]*x[j]
                    d -= dot(H[u], X[u])*dx*pow(x[u], -1, P)
            assert d % P == T[i][j]
            assert bool(T[i][j]) == (i != j)
    assert rank(T) == rank(T+frame) == r+1
    assert rank([row[s:] for row in T]) == r
    # The row space of T must recover Z and the original direction.
    F = D.tr(frame)
    if r <= 3:
        for idx in combinations(Z, r):
            assert rank([X[j] for j in idx]) == r
        for idx in combinations(range(n), r+1):
            assert rank([F[j] for j in idx]) == (r if idx[0] >= s else r+1)
    if r == 2:
        hits = 0
        for idx in combinations(range(n), m):
            if rank([F[j] for j in idx]) < r+1:
                hits += 1
                assert idx == tuple(Z)
        assert hits == 1
    return n*n, comb(n, m) if r == 2 else 0


def verify():
    D.p = P
    rng = Random(310589)
    results = [test(r, extra, mode, rng) for r in (2, 3, 4) for extra in (0, 1, 2)
               for mode in range(2 if extra else 1)]
    print("Marked conormals", len(results), "entry derivatives, silent sets",
          *[sum(row) for row in zip(*results)])


if __name__ == "__main__":
    verify()
