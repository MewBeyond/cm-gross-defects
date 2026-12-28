"""All isolated multiple fibres in size thirteen at the degree-26 example.

An independent audit with python-flint and NumPy. Only finite fields are
used, with the two constructions evaluated on every choice of silent set.
"""

from collections import Counter
import json
from math import prod
from pathlib import Path
from itertools import combinations, combinations_with_replacement as powers
import numpy as np
from flint import ctx, nmod_mat, nmod_poly

import descent as D
from normal import regulator

if not __debug__:
    raise RuntimeError("Run with assertions enabled")
ctx.threads = 1
P = 2526299
SLOTS = tuple(range(13))


def matrix(A):
    return nmod_mat(A.tolist() if isinstance(A, np.ndarray) else A, P)


def values(A, cols=None):
    return np.array([list(map(int, v[:cols])) for v in A.tolist()], dtype=np.int64)


def mat0(A):
    return np.asarray(A, dtype=np.int64)


def select(R, Z):
    assert D.p == P
    active = [i for i in SLOTS if i not in Z]
    assert len(active) + len(Z) == 13
    o = tuple(active) + tuple(Z)
    r = mat0(R)[np.ix_(o, o)]
    s = len(active)
    x = mat0(D.kernel(r[s:, :s].tolist())).T
    assert not (r[s:, :s] @ x % P).any()
    return s, r, x


def quotient(t, selectors, rank):
    # Common moment kernel in one degree. Restrict to the list of
    # monomials divisible by each parameter coordinate in turn.
    blocks = [t[ids] for ids in selectors]
    _, pivots = independent(blocks[0].T)
    assert len(pivots) == rank
    inv = matrix(blocks[0][pivots]).inv()
    first = matrix(blocks[0])
    ops = [inv * matrix(x[pivots]) for x in blocks[1:]]
    assert all(first * T == matrix(x) for T, x in zip(ops, blocks[1:]))
    return ops


def independent(M):
    C, n = matrix(M).rref()
    m = values(C)[:n]
    pivots = (m != 0).argmax(axis=1)
    return m, pivots


# Ternary forms in a chart where the first coordinate is one.
def grid(degree):
    return [(i, j) for i in range(degree + 1) for j in range(degree - i + 1)]


def volume(A):
    # Simultaneous determinants and normalized kernel columns at the points.
    W = A.copy()
    m, n, d = W.shape
    sign = np.ones(m, dtype=np.int64)
    for j in range(n):
        t = np.flatnonzero(W[:, j, j] == 0)
        for e in t:
            k = next((k for k in range(j + 1, n) if W[e, k, j]), None)
            if k is None:
                return None
            W[e, [j, k]] = W[e, [k, j]]
            sign[e] *= -1
        piv = W[:, j, j].copy()
        sign = sign * piv % P
        inv = mat0([pow(int(z), -1, P) for z in piv])
        W[:, j, j + 1 :] = W[:, j, j + 1 :] * inv[:, None] % P
        v = W[:, :, j].copy()
        v[:, j] = 0
        W[:, :, j + 1 :] = (W[:, :, j + 1 :] - v[:, :, None] * W[:, None, j, j + 1 :]) % P
    return sign, -W[:, :, n:] % P


def frame(r, X, coords):
    s = 8
    m = coords.shape[0]
    x = np.zeros((m, 13), dtype=np.int64)
    x[:, :s] = coords @ X.T % P
    rx = x @ r.T % P
    M = x[:, :s, None] * r[None, :s, :] % P
    idx = np.arange(s)
    M[:, idx, idx] = (M[:, idx, idx] - rx[:, :s]) % P
    # The first free coordinate equals one in this chart.
    assert (x[:, 5] == 1).all() and not rx[:, 8:].any()
    piv = [0, 1, 2, 3, 4, 6, 7, 8]
    result = volume(M[:, :, piv + [9, 10, 11, 12]])
    if result is None:
        return None
    scale, W = result
    Y = np.zeros((m, 13, 4), dtype=np.int64)
    Y[:, piv] = W
    Y[:, 9:] = np.eye(4, dtype=np.int64)
    assert not ((M @ Y) % P).any()
    return x, Y, scale


# All products of two residues are reduced before taking another
# product. Even a length-630 dot product is below 2**63.
def rowvalues(r, X, coords):
    result = frame(r, X, coords)
    if result is None:
        return None
    x, Y, scale = result
    U = Y[:, 8:]
    V = (r[8:] @ Y) % P
    i, j = mat0(list(combinations(range(4), 2))).T
    L = (U[:, :, i] * V[:, :, j] - U[:, :, j] * V[:, :, i]) % P
    # Cross product of five rows of length six, with maximal minors.
    b = np.zeros((len(x), 6), dtype=np.int64)
    for k in range(6):
        v = volume(np.delete(L, k, axis=2))
        if v is None:
            return None
        b[:, k] = (-1) ** k * v[0] % P
    assert not ((L @ b[:, :, None]) % P).any()
    # The cube compensates for the determinant of the exterior square
    # of a change of frame in dimension four.
    b = b * ((scale**2 % P) * scale % P)[:, None] % P
    A = np.zeros((len(x), 4, 4), dtype=np.int64)
    A[:, i, j], A[:, j, i] = b, -b
    a = (((Y @ A) % P) @ Y.transpose(0, 2, 1)) % P
    i, j, k = mat0(list(combinations(range(13), 3))).T
    return (x[:, i] * a[:, j, k] - x[:, j] * a[:, i, k] + x[:, k] * a[:, i, j]) % P


def evaluation(coords, deg):
    return mat0(
        [[pow(int(t), i, P) * pow(int(u), j, P) % P for i, j in grid(deg)] for h, t, u in coords]
    )


def gen(r, X):
    for b in (0, 23, 51, 90, 137, 281, 405, 612, 811, 1027):
        C = mat0([[1, i + b, j + 2 * b] for i, j in grid(22)])
        M = rowvalues(r, X, C)
        if M is not None:
            break
    assert M is not None
    V = evaluation(C, 22)
    c = values(matrix(V).solve(matrix(M)))
    w = mat0([[1, 666, 116], [1, 39, 280], [1, 97, 11]])
    f = rowvalues(r, X, w)
    assert ((evaluation(w, 22) @ c) % P == f).all()
    return independent(c.T)


def kernels(B, selectors, scale, rank):
    W, t = matrix(B).nullspace()
    assert t == rank
    U = values(W, t)
    col = [U[row] for row in selectors]
    V = sum(a * block for a, block in zip(scale, col)) % P
    _, pivots = independent(V.T)
    assert len(pivots) == rank
    inv = matrix(V[pivots]).inv()
    ops = [inv * matrix(M[pivots]) for M in col]
    M = matrix(V)
    assert all(M * A == matrix(A0) for A, A0 in zip(ops, col))
    return ops


def base(r, X):
    rx = r[:8, :8] @ X % P
    pts = []
    for i in range(8):
        (t,) = D.kernel([X[i].tolist(), rx[i].tolist()])
        pts.append(t)
    return mat0(pts)


def full_rank(R, Z):
    # Seven bilinear forms in three parameters on each side.
    s, r, X = select(R, Z)
    assert s == 8
    L = mat0(D.kernel(r[:8, 8:].T.tolist())).T
    assert X.shape == L.shape == (8, 3)
    B = r[:8, :8]
    a, b = B @ X % P, B.T @ L % P
    c = (a[:, :, None] * L[:, None, :] - X[:, :, None] * b[:, None, :]) % P
    assert not (c.sum(axis=0) % P).any()
    u = list(powers(range(3), 2))
    v = {m: i for i, m in enumerate(powers(range(3), 3))}
    H = np.zeros((len(u), 7, len(v), 3), dtype=np.int64)
    for j in range(3):
        H[np.arange(len(u)), :, [v[tuple(sorted(m + (j,)))] for m in u], :] = c[None, :7, j, :]
    assert matrix(H.reshape(-1, 30)).rank() == 30
    pts = base(r, X)
    assert len({tuple(t) for t in pts}) == 8
    assert np.count_nonzero((pts @ X.T) % P) == 56
    # Each base point has just the indicated vanishing pair.
    for i in range(8):
        assert not (pts[i] @ X[i]) % P
        assert not (pts[i] @ a[i]) % P
    return True


T0 = nmod_poly([0, 1], P)
unit = nmod_poly([1], P)


def modsolve(A, B, h):
    # Gauss-Jordan elimination in an explicitly reduced finite algebra.
    C = [a + b for a, b in zip(A, B)]
    n = len(C)
    for j in range(n):
        g, u, _ = C[j][j].xgcd(h)
        assert g.is_one()
        y = C[j][j + 1 :]
        U = [(u * x) % h for x in y]
        C[j][j + 1 :] = U
        for i in range(n):
            if i == j:
                continue
            t = C[i][j]
            C[i][j + 1 :] = [v - (t * w) % h for v, w in zip(C[i][j + 1 :], U)]
    return [v[n:] for v in C]


def recheck(r, s, X, pars, h):
    x = [sum(int(c) * z for c, z in zip(u, pars)) for u in X]
    v = [[int(w) for w in a] for a in r]
    y = [sum(c * z for c, z in zip(u, x)) for u in v]
    assert not any(y[s:])
    assert all(z.gcd(h).is_one() for z in x)
    C = [[x[i] * v[i][j] - int(i == j) * y[i] for j in SLOTS] for i in range(s)]
    rows = 8
    piv = list(range(8)) if s == 9 else [0, 1, 2, 3, 4, 6, 7, 8]
    A = [[u[j] for j in piv] for u in C[:rows]]
    B = [[-c for c in u[9:]] for u in C[:rows]]
    Y = modsolve(A, B, h)
    Z = [[0 * unit] * 4 for _ in SLOTS]
    for i, t in zip(piv, Y):
        Z[i] = t
    for i in range(4):
        Z[9 + i][i] = unit
    assert all(not sum((a * b) % h for a, b in zip(u, z)) for u in C for z in zip(*Z))
    U = Z[s:]
    V = [[sum(a * b for a, b in zip(u, z)) for z in zip(*Z)] for u in v[s:]]
    pairs = list(combinations(range(4), 2))
    W = [[(u[i] * w[j] - u[j] * w[i]) % h for i, j in pairs] for u, w in zip(U, V)]

    def pair(i, j):
        a, b = W[i], W[j]
        return sum((-1) ** (k in (1, 4)) * a[k] * b[5 - k] for k in range(6)) % h

    # All diagonal entries are zero in the wedge Gram matrix.
    a, b, c, d, e, f = [pair(i, j) for i, j in pairs]
    X1, X2, X3 = a * f % h, b * e % h, c * d % h
    disc = ((X1 - X2 - X3) ** 2 - 4 * X2 * X3) % h
    assert disc.gcd(h).is_one()
    if s == 8:
        # Show dependence also by a direct linear combination in every factor.
        inv = [[pair(i, j) for j in range(4)] for i in range(4)]
        G = [inv[i][j] for i, j in ((0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3))]
        assert G == [a, b, c, d, e, f]
        # First exchange the zero diagonal with entries in positions 01 and 23.
        order = [1, 0, 3, 2]
        L = modsolve([inv[i] for i in order], [[pair(i, 4)] for i in order], h)
        assert all(
            sum((row[0] * W[i][j]) % h for i, row in enumerate(L)) == W[4][j] for j in range(6)
        )
    data = []
    # Check irreducibility separately by Frobenius powers.
    unit0, ff = h.factor()
    assert int(unit0) == 1 and all(e == 1 for g, e in ff)
    assert prod(g for g, _ in ff) == h and h.gcd(h.derivative()).is_one()
    for g, e in ff:
        assert int(g.leading_coefficient()) == 1
        k = g.degree()
        assert T0.pow_mod(P**k, g) == T0 % g
        for j in range(2, k + 1):
            if k % j == 0 and D.prime(j):
                assert (T0.pow_mod(P ** (k // j), g) - T0).gcd(g).is_one()
        sign = pow(int(g.resultant(disc)), (P - 1) // 2, P)
        assert sign in (1, P - 1)
        data.append(g.degree() if sign == 1 else -g.degree())
    return sorted(data, key=lambda t: (abs(t), -t))


def allfour(R, Z):
    s, r, X = select(R, Z)
    L = mat0(D.kernel(r[:s, s:].T.tolist())).T
    B = r[:s, :s]
    a, b = B @ X % P, B.T @ L % P
    c = (a[:, :, None] * L[:, None, :] - X[:, :, None] * b[:, None, :]) % P
    assert not (c.sum(axis=0) % P).any()
    u = list(powers(range(5), 4))
    v = {m: i for i, m in enumerate(powers(range(5), 5))}
    idx = [[v[tuple(sorted(m + (j,)))] for m in u] for j in range(5)]
    H = np.zeros((len(u), 8, len(v), 5), dtype=np.int64)
    for j in range(5):
        H[np.arange(len(u)), :, idx[j], :] = c[None, :8, j, :]
    W, rank = matrix(H.reshape(len(u) * 8, -1)).nullspace()
    assert rank == 70
    selectors = [(5 * mat0(row)[:, None] + np.arange(5)).ravel() for row in idx]
    ops = quotient(values(W, 70), selectors, 70)
    T = ops[0]
    h = T.charpoly()
    assert h.gcd(h.derivative()).is_one()
    assert all(T * f == f * T for f in ops[1:])
    a = values(T)
    K = [mat0([1] + [0] * 69)]
    for _ in range(69):
        K.append(K[-1] @ a % P)
    M = matrix(mat0(K))
    c0 = mat0([int(t) for t in h.coeffs()[:-1]])
    assert not ((c0 @ mat0(K) + K[-1] @ a) % P).any()
    extra = values(matrix([values(Q)[0].tolist() for Q in ops[1:]]) * M.inv())
    fs = [unit, T0] + [nmod_poly(x.tolist(), P) for x in extra]
    return recheck(r, s, X, fs, h)


def allfive(R, Z):
    assert full_rank(R, Z)
    s, r, X = select(R, Z)
    B, _ = gen(r, X)
    assert B.shape == (63, 276)
    positions = {m: i for i, m in enumerate(grid(22))}
    idx = [[positions[a + u, b + v] for a, b in grid(21)] for u, v in [(0, 0), (1, 0), (0, 1)]]
    scale = [1, 1, 1]
    A, T, Y = kernels(B, idx, scale, 213)
    assert T * Y == Y * T
    bases = base(r, X)
    Z0 = bases @ scale % P
    assert all(Z0)
    poles = [int(x) * pow(int(y), -1, P) % P for x, y in zip(bases[:, 1], Z0)]
    assert len(set(poles)) == 8
    poly = T.charpoly()
    a = values(T)
    # A cyclic row on the simple part after removing the eight jet spaces.
    v = mat0([1] + [0] * 212)
    for q in poles:
        poly, rest = divmod(poly, nmod_poly([-q, 1], P) ** 6)
        assert not rest
        for _ in range(3):
            v = (v @ a - q * v) % P
    assert all(poly(t) != 0 for t in poles)
    assert poly.gcd(poly.derivative()).is_one()
    K = [v]
    for _ in range(164):
        K.append(K[-1] @ a % P)
    K = mat0(K)
    check = mat0([int(t) for t in poly.coeffs()[:-1]])
    assert not ((check @ K + K[-1] @ a) % P).any()
    piv = independent(K)[1]
    assert len(piv) == 165
    w = v @ values(Y) % P
    c = values(matrix([w[piv].tolist()]) * matrix(K[:, piv]).inv())[0]
    assert not ((c @ K - w) % P).any()
    y = nmod_poly(c.tolist(), P)
    return recheck(r, s, X, [unit - T0 - y, T0, y], poly)


def verify():
    # A signed degree is positive for a split test over the field of
    # the closed point, negative for a nonsplit one.
    result = json.loads(Path(__file__).with_name("fibres53.json").read_text())
    R = regulator(53)
    for size, method in [(4, allfour), (5, allfive)]:
        C = Counter()
        rows = result[str(size)]
        for Z, item in zip(combinations(SLOTS, size), rows, strict=True):
            signed = method(R, Z)
            assert signed == item[0], (Z, signed)
            C.update(signed)
        print(
            "silent, rational split, rational nonsplit, geometric",
            size,
            C[1],
            C[-1],
            sum(abs(k) * n for k, n in C.items()),
        )


if __name__ == "__main__":
    verify()
