"""Rectangular degrees, the quadratic obstruction and a simultaneous example.

The rational example uses exact Pluecker coordinates. Quadratic splitting
fields are separated by a full-rank table of residue symbols. The tangent
tests take place over a finite field and check the normal equations directly.
"""
from fractions import Fraction
from itertools import combinations, product
from math import factorial, isqrt, prod
from random import Random

from flags import mul, solve, transpose
from geometry import basis, dot, ker, rank
from octic import det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def rectangular():
    """Column scaling makes every entry in the Porteous determinant integral."""
    values = {}
    for r in range(2, 11):
        for z in range(9):
            m = r+z
            C = [[factorial(m+j)//factorial(m+j-i) for j in range(r)] for i in range(r)]
            b = Fraction(factorial(m*r)*det(C), prod(factorial(m+j) for j in range(r)))
            hooks = prod(m+r-i-j-1 for i in range(r) for j in range(m))
            assert b.denominator == 1 and b > 1 and hooks*b == factorial(m*r)
            values[r, z] = int(b)
            if r == 2:
                assert b*(m+1)*factorial(m)**2 == factorial(2*m)
    assert [values[r, 0] for r in range(2, 5)] == [2, 42, 24024]
    return len(values)


def folds():
    p = 1000000007
    rng = Random(65001)
    count = 0
    for r in range(2, 6):
        for z in range(4):
            m, q = r+z, r*(r+z)
            for extra in (0, 3):
                n = q+extra
                X = [[rng.randrange(1, p) for _ in range(r)] for _ in range(n)]
                Y = [[rng.randrange(1, p) for _ in range(m)] for _ in range(n+z)]
                # G has an identity on top and zero rows at the bottom.
                for i in range(q):
                    Y[i][0] = -dot(X[i][1:], Y[i][1:r], p)*pow(X[i][0], -1, p) % p
                N = mul([row[:r] for row in Y], transpose(X), p)
                assert rank(N, n, p) == r
                assert all((a == 0) == (i == j < q)
                           for i, row in enumerate(N) for j, a in enumerate(row))
                if extra:
                    assert sum(N[i][i] for i in range(q, n)) % p
                T = [[a*b % p for a in y for b in x] for y, x in zip(Y[:q], X[:q], strict=True)]
                delta, = ker(transpose(T), q, p)
                assert all(delta)
                assert ker(T, q, p) == [tuple(int(i == j) for i in range(m) for j in range(r))]
                # Build M from independent annihilator bases and a dense change of frame.
                U = ker(transpose(X), n, p)
                V = ker(transpose(Y), n+z, p)
                assert len(U) == len(V) == n-r
                D = [[rng.randrange(p) for _ in U] for _ in U]
                M = mul(mul(transpose(V), D, p), U, p)
                assert rank(M, n, p) == n-r
                assert all(not any(col) for col in mul(M, X, p)+mul(transpose(Y), M, p))
                assert all(not any(row) for row in mul(transpose(N), M, p)+mul(M, transpose(N), p))
                E = [[(delta[i] if i == j < q else 0) for j in range(n)] for i in range(n+z)]
                EX = mul(E, X, p)
                YtE = mul(transpose(Y), E, p)
                assert rank(EX, r, p) == r and rank(YtE, n, p) == m
                # No inverse formula is assumed. Solve M X' = E X with r rows fixed.
                M1 = M+[list(v) for v in basis(n)[:r]]
                B = EX+[[0]*r for _ in range(r)]
                X1 = solve(M1, B, p)
                Q = mul(YtE, X1, p)
                assert sum(Q[i][i] for i in range(r)) % p
                flat = [x for row in Q for x in row]
                assert rank(T+[flat], q, p) == q
                assert not any(any(row) for row in mul(YtE, X, p))
                # A single unfrozen entry transverse to the branch completes the rank.
                extra_normal = [a*b % p for a in Y[0] for b in X[1]]
                assert rank(T+[extra_normal], q, p) == q
                count += 1
    return count


R = [
    [-47, 528, 840, 76, -362, -303],
    [-543, 674, 648, -206, 613, -21],
    [-532, 87, -108, 254, 91, -391],
    [-578, 391, 3, 387, -861, 623],
    [-249, 836, -569, 166, 273, -228],
    [858, -596, -281, -827, 792, 648],
]


def disc(A, J, c):
    """Eliminate the frozen rows, retaining four active positions A."""
    D = [[R[i][j]-(c[t] if i == j else 0)
          for j in J] for t, i in enumerate(J)]
    d = det(D)
    assert d
    # Bordered determinants are the Schur complement times d.
    def slot(i, j):
        return det([row+[R[t][j]] for row, t in zip(D, J, strict=True)] +
                   [[R[i][t] for t in J]+[R[i][j]]])
    S = [[slot(i, j) for j in A] for i in A]
    assert all(any(slot(i, j) for j in A) for i in range(6) if i not in A+J)
    for k in range(len(J)):
        assert any(det([row[:k]+[R[i][j]]+row[k+1:] for row, i in zip(D, J, strict=True)])
                   for j in A)
    # Each row gives one linear equation on the six exterior coordinates.
    edges = tuple(combinations(range(4), 2))
    W = [[S[i][b] if a == i else -S[i][a] if b == i else 0 for a, b in edges]
         for i in range(4)]
    def cols(idx):
        return [[row[j] for j in idx] for row in W]
    piv = next(C for C in combinations(range(6), 4) if det(cols(C)))
    h = det(cols(piv))
    def cramer(k):
        x = [h if j == k else 0 for j in range(6)]
        for i, j in enumerate(piv):
            x[j] = -det(cols(piv[:i]+(k,)+piv[i+1:]))
        assert all(sum(a*b for a, b in zip(row, x, strict=True)) == 0 for row in W)
        return x
    x, y = [cramer(k) for k in range(6) if k not in piv]
    assert all(a or b for a, b in zip(x, y, strict=True))
    def klein(w):
        return w[0]*w[5]-w[1]*w[4]+w[2]*w[3]
    a, b = klein(x), klein(y)
    hxy = klein([u+v for u, v in zip(x, y, strict=True)])-a-b
    return hxy*hxy-4*a*b


def simultaneous():
    discs = []
    for A in combinations(range(6), 4):
        rest = tuple(i for i in range(6) if i not in A)
        discs.append(disc(A, (), ()))
        for i in rest:
            for c in range(3):
                discs.append(disc(A, (i,), (c,)))
        for c in product(range(2), repeat=2):
            discs.append(disc(A, rest, c))
    assert len(discs) == 165 and all(discs)
    # Any square dependence must vanish under every row of this table.
    piv = {}
    symbols = []
    for p in range(3, 6001, 2):
        if any(p % j == 0 for j in range(3, isqrt(p)+1, 2)):
            continue
        if any(x % p == 0 for x in discs):
            continue
        row = [int(pow(x, (p-1)//2, p) == p-1) for x in discs]
        w = sum(a << i for i, a in enumerate(row))
        while w:
            i = w.bit_length()-1
            if i not in piv:
                piv[i] = w
                symbols.append(row)
                break
            w ^= piv[i]
        if len(piv) == len(discs):
            assert rank(symbols, len(discs), 2) == 165
            return len(discs), p
    raise AssertionError("insufficient independent quadratic characters")


if __name__ == "__main__":
    print(f"Fields: {rectangular()} hook and determinant comparisons, {folds()} fold tests")
    n, last = simultaneous()
    assert last == 2203
    print(f"Six by six: {n} independent quadratic classes, last prime {last}")
