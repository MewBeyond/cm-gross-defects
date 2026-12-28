"""Two successive rational eliminations in exact finite-field samples.

Test both ranks directly in the original coordinates. Reconstruct each
dropped column from the parameters in the proof. Frozen diagonals, extra
rows, a right kernel forced by the left rank and empty sets are included.
"""
from itertools import combinations
from random import Random

from geometry import basis, dot, ker, rank, rref, signed, size

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def need(b, k, f=0):
    return b*(2**k-1)+k+2**k*f


def groups(excess, steps, spare):
    m = []
    n = spare
    for j in range(steps, 0, -1):
        m.insert(0, n+excess+j)
        n += m[0]
    assert all(a > 0 for a in m)
    assert n == need(excess+steps-1, steps, spare)
    return m


def bound(z, left, right):
    g = groups(z-left, right, 0)
    h = groups(z, left, sum(g))
    return sum(g)+sum(h)


def rect(M, A, C):
    return [[M[i][j] for j in C] for i in A]


def tr(M):
    return list(map(list, zip(*M, strict=True)))


def step(M, A, C, V, U, block, future, p):
    """Only A by C is considered independent. Other entries stay in place."""
    assert set(V) <= set(A) and set(U) <= set(C)
    assert set(block+future) <= set(V) & set(U)
    W = [i for i in U if i not in future]
    T = [i for i in V if i not in block]
    assert len(W) == len(T)+1
    u, = ker(rect(M, T, W), len(W), p)
    pivot = block[0]
    d = pow(u[W.index(pivot)], -1, p)
    v = [0]*len(M)
    for i, a in zip(W, u, strict=True):
        v[i] = a*d % p
        assert v[i]
    assert v[pivot] == 1
    residual = {i: dot(M[i], v, p) for i in A}
    assert all(residual[i] == 0 for i in T)
    assert all(residual[i] != 0 for i in A if i not in V)
    slopes = {i: residual[i]*pow(v[i], -1, p) % p for i in block}
    exterior = {i: residual[i] for i in A if i not in V}
    free = [j for j in C if j != pivot]
    parameters = len(A)*len(free)+len(W)-1+len(slopes)+len(exterior)
    assert parameters == len(A)*len(C)
    N = [r[:] for r in M]
    for i in block:
        N[i][i] = (N[i][i]-slopes[i]) % p
    for i in V:
        assert dot(N[i], v, p) == 0
    # Inverse substitution in the active rectangle uses no pivot entries.
    for i in A:
        total = exterior.get(i, 0)+slopes.get(i, 0)*v[i]
        other = sum((N[i][j]+(slopes.get(i, 0) if i == j else 0))*v[j] for j in free)
        assert (total-other) % p == M[i][pivot]
    return N, pivot, v


def sweep(M, A, C, V, U, D, steps, spare, p):
    cols, live = C[:], U[:]
    pivots, vectors = [], []
    for m in groups(len(V)-len(U), steps, spare):
        block, D = D[:m], D[m:]
        M, pivot, v = step(M, A, cols, V, live, block, D, p)
        cols.remove(pivot)
        live.remove(pivot)
        pivots.append(pivot)
        vectors.append(v)
    assert len(D) == spare
    assert [[v[j] for j in pivots] for v in vectors] == [list(x) for x in basis(steps)]
    return M, pivots, vectors, D


def normalize(M, V, U, pivots, p):
    # Solve again using the original uncompressed row set and pivot values.
    fixed = [int(i in pivots) for i in range(len(M))]
    free = [i for i in U if i not in pivots]
    aug = [[M[i][j] for j in free]+[-dot(M[i], fixed, p)] for i in V]
    b, piv = rref(aug, len(free), p)
    assert piv == list(range(len(free)))
    for j, row in zip(free, b, strict=True):
        fixed[j] = row[-1] % p
    assert all(dot(M[i], fixed, p) == 0 for i in V)
    return fixed


def trial(z, left, right, slack, exterior, rng, p):
    h = bound(z, left, right)
    s = h+slack
    k, w = max(right, left-z), max(right, left+z)
    n = s+z+exterior
    order = list(range(n))
    rng.shuffle(order)
    U, V, D = order[:s], order[:s+z], order[:h]
    Z = V[s:]
    R = [[rng.randrange(p) for _ in order] for _ in order]
    M = [r[:] for r in R]
    assert rank(M, n, p) == n
    frozen = {i: j*j for j, i in enumerate(U[h:])}
    for i, a in frozen.items():
        M[i][i] = (M[i][i]-a) % p
    f = sum(groups(z-left, right, 0))
    Y, T, L, Q = sweep(tr(M), order, order, V, U, D, left, f, p)
    A = [i for i in order if i not in T]
    V1 = [i for i in V if i not in T]
    N, P, H, empty = sweep(tr(Y), A, order, V1, U, Q, right, 0, p)
    assert empty == [] and set(T).isdisjoint(P)
    assert all(dot(c, u, p) == 0 for c in L for j, u in enumerate(tr(N)) if j in V)
    assert all(dot(N[i], v, p) == 0 for v in H for i in V)
    assert all(R[i][j] == N[i][j] for i in order for j in order if i != j or i not in U)
    assert rank(rect(N, V, U), s, p) == s-k
    assert rank(rect(N, U, V), len(V), p) == len(V)-w
    x = normalize(N, V, U, P if right else U[:k], p)
    if right:
        assert x == [sum(col) % p for col in zip(*H, strict=True)]
    y = [dot(r, x, p) for r in R]
    assert {i for i in order if x[i]} == set(U)
    assert {i for i in order if not x[i] and not y[i]} == set(Z)
    assert all((R[i][i]-N[i][i])*x[i] % p == y[i] for i in U)
    assert all(y[i] for i in D)
    assert all(frozen[i]*x[i] % p == y[i] for i in frozen)
    pairs = list(zip(basis(n), R, strict=True))
    assert size(pairs, x, p) == k
    assert size(pairs, x, p, False) == w
    if n <= 28:
        assert size(signed(pairs, p), [0]+x, p) == k
        assert size(signed(pairs, p), [0]+x, p, False) == w
    # A second completion using zero input diagonal on the variable positions.
    for i in D:
        M[i][i] = 0
    B, T2, L2, Q2 = sweep(tr(M), order, order, V, U, D, left, f, p)
    # The normalized vectors on already assigned rows are invariant.
    N2, P2, H2, _ = sweep(tr(B), A, order, V1, U, Q2, right, 0, p)
    assert (T, L, P, H, N) == (T2, L2, P2, H2, N2)
    return left+right


def minor_test():
    # Every possible first square block in a rectangular Cauchy sample.
    p = 101
    A, C = list(range(6)), list(range(5))
    M = [[pow(i+j+1, -1, p) for j in A] for i in A]
    count = 0
    for r in range(len(C)+1):
        for T in combinations(A, r):
            for W in combinations(C, r):
                assert rank(rect(M, T, W), r, p) == r
                count += 1
    return count


def run():
    rng = Random(38209)
    p = 1000000007
    assert [bound(0, 0, k) for k in range(1, 6)] == [1, 5, 17, 49, 129]
    assert [groups(0, k, 0) for k in (2, 3)] == [[3, 2], [9, 5, 3]]
    assert all(bound(0, 0, k) < (4**k-1)//3 for k in range(3, 81))
    shapes = set()
    total = columns = 0
    for z in range(9):
        for k in range(1, 10):
            for t in range(max(k-z, 0), k+z+1):
                left, right = (0, k) if t == max(k-z, 0) else ((t, 0) if t == k+z else (t, k))
                assert max(right, left-z) == k and max(right, left+z) == t+z
                h = bound(z, left, right)
                assert k*(k+z)+t*(t+z-k) <= h
                if h <= 52 or (z == 0 and k == 5):
                    shapes.add((z, left, right))
    for z, left, right in sorted(shapes):
        for a, b in ([(0, 1)] if right == 5 else [(0, 0), (2, 3)]):
            columns += 2*trial(z, left, right, a, b, rng, p)
            total += 1
    print("Rational elimination shapes", len(shapes), "marked completions", total,
          "pivot recoveries", columns, "Cauchy minors", minor_test())


if __name__ == "__main__":
    run()
