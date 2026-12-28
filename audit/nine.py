"""Disjoint nonreal solutions of a diagonal completion problem of order nine.

All numbers are integers. Pairs represent Gaussian integers. The center, its
Jacobian and the candidate left inverse are scaled by D. Products have
denominator D**2. Nothing about the quality of a rounded inverse is assumed.
"""
from itertools import combinations
import re

from octic import det
import json
from pathlib import Path

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

ZERO = (0, 0)
D = 10**24
N = 27


def mul(z, w):
    a, b = z
    c, d = w
    return a*c-b*d, a*d+b*c


def sub(z, w):
    return z[0]-w[0], z[1]-w[1]


def l1(z):
    return abs(z[0])+abs(z[1])


def dot(x, y):
    t = [mul(a, b) for a, b in zip(x, y)]
    return (sum(a for a, _ in t), sum(b for _, b in t))


def divide(z, w):
    # Floor both components of D*z/w, with no real-number operation.
    a, b = w
    d = a*a+b*b
    r, s = mul(z, (a, -b))
    return (D*r//d, D*s//d)


def candidate(J):
    """Gauss-Jordan elimination only proposes a witness for the next tests."""
    U = [row+[(D*int(i == j), 0) for j in range(N)] for i, row in enumerate(J)]
    for j in range(N):
        r = max(range(j, N), key=lambda i: l1(U[i][j]))
        U[j], U[r] = U[r], U[j]
        U[j] = [divide(z, U[j][j]) for z in U[j]]
        for i in range(N):
            if i != j and U[i][j] != ZERO:
                t = U[i][j]
                for k in range(j, 2*N):
                    a, b = mul(t, U[j][k])
                    U[i][k] = sub(U[i][k], (a//D, b//D))
    return [row[N:] for row in U]


def check(M, pivots, x):
    assert len(pivots) == 3 and sorted(set(pivots)) == pivots
    free = [i for i in range(9) if i not in pivots]
    assert len(free) == 6 and len(x) == N
    assert all(len(z) == 2 and all(type(a) is int for a in z) for z in x)
    X = [[ZERO]*3 for _ in range(9)]
    for j, i in enumerate(pivots):
        X[i][j] = (D, 0)
    for k, i in enumerate(free):
        X[i] = x[9+3*k:12+3*k]
    J = [[ZERO]*N for _ in range(N)]
    values = []
    for i in range(9):
        row = [(D*a, 0) for a in M[i]]
        row[i] = sub(row[i], x[i])
        for j in range(3):
            values.append(dot(row, [u[j] for u in X]))
            J[3*i+j][i] = sub(ZERO, X[i][j])
            for k, u in enumerate(free):
                J[3*i+j][9+3*k+j] = row[u]
    C = candidate(J)
    # The three tests do not depend on the algorithm for finding C.
    residual = max(map(l1, values))
    bound = max(sum(map(l1, row)) for row in C)
    error = max(sum(l1(sub((D**2*int(i == j), 0), dot(row, col)))
                    for j, col in enumerate(zip(*J))) for i, row in enumerate(C))
    assert residual*10**19 <= D**2
    assert bound <= D*10**6
    assert error*8 <= D**2
    return residual, bound, error


def exact_seven(M):
    v = [1, 0, 1, -2, 0, 0, 1, 1, -1]
    w = [0, 2, -2, 4, 1, 2, -5, 2, -4]
    G, P = [0, 2, 3], [4, 5]
    assert v[0] == 1 and not v[4] and not v[5] and not w[0] and w[4] == 1
    assert all(v[i] for i in G) and all(w[i] for i in P)
    N = [r[:] for r in M]
    for i, x in zip(G, [2, -1, 2]):
        N[i][i] -= x

    def minor(B, rows, cols):
        return det([[x for j, x in enumerate(r) if j not in cols]
                    for i, r in enumerate(B) if i not in rows])

    def inverse_sum(B, rows, cols, expected):
        a = abs(minor(B, rows, cols))
        # Rows of the adjugate use cofactors at a fixed column.
        sums = [sum(abs(minor(B, rows+[i], cols+[j])) for i in range(9) if i not in rows)
                for j in range(9) if j not in cols]
        assert a and max(sums) == expected*a

    assert sum(map(abs, v)) == 7 and max(map(abs, w)) == 5
    assert minor(M, G, P+[0]) == -3 and minor(N, P, [0, 4]) == 4
    inverse_sum(M, G, P+[0], 8)
    inverse_sum(N, P, [0, 4], 9)
    for i, x in zip(P, [3, 4]):
        N[i][i] -= x
    for u in (v, w):
        for r in N:
            assert sum(x*y for x, y in zip(r, u)) == 0
    assert minor(N, P, [0, 4]) == 4
    print("Order nine, integer rank-seven witness, pivots -3 and 4")


def verify(path):
    M, digits, centers = json.loads(Path(path).read_text(encoding="utf8"))
    assert type(digits) is int and 10**digits == D and len(centers) == 21
    assert len(M) == 9 and all(len(r) == 9 for r in M)
    assert all(type(z) is int for r in M for z in r)
    assert not any(M[i][i] for i in range(9))
    checks = [check(M, P, x) for P, x in centers]
    # The first coordinates alone separate all boxes and their conjugates.
    roots = [(x[0][0], sign*x[0][1]) for _, x in centers for sign in (1, -1)]
    margin = min(l1(sub(z, w)) for z, w in combinations(roots, 2))
    assert margin*10**9 > 2*D
    assert 8*(10**6*2) < 10**9 and 2*10**6*10**9 < 10**19
    print("Order nine, scaled center residual, inverse bound and inverse error",
          *(max(c) for c in zip(*checks)))
    print("Conjugate boxes", len(roots), "minimum scaled first-coordinate separation", margin)
    if Path(path).name == "boxes.json":
        tex = (Path(__file__).resolve().parents[1]/"paper"/"nine.tex").read_text(encoding="utf8")
        mat = tex.split(r"\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0]
        assert list(map(int, re.findall(r"-?\d+", mat))) == sum(M, [])
        assert str(margin) in tex
        assert all(abs(v) <= 1 for r in M for v in r)
        exact_seven(M)
    return M


if __name__ == "__main__":
    verify(Path(__file__).with_name("boxes.json"))
