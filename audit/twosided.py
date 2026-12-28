"""Reconstruct two overlapping blocks and check both nullities exactly."""
from itertools import product
from random import Random

from geometry import basis, dot, proj, rref, size

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def pivots(M, s, p):
    # The reduced rows give the coefficients of dependent columns.
    reduced, J = rref(M, s, p)
    c = {i: [r[i] for r in reduced] for i in range(s) if i not in J}
    return J, c


def check(R, x, p):
    n = len(x)
    y = [dot(r, x, p) for r in R]
    I = [i for i, a in enumerate(x) if a]
    Z = [i for i, a in enumerate(x) if not (a or y[i])]
    s, z = len(I), len(Z)
    L = [y[i]*pow(x[i], -1, p) % p for i in I]
    M = [[(R[i][j] - (a == b)*L[b]) % p for b, j in enumerate(I)]
         for a, i in enumerate(I+Z)]
    N = [[(R[j][i] - (a == b)*L[b]) % p for b, j in enumerate(I)]
         for a, i in enumerate(I+Z)]
    J, c = pivots(M, s, p)
    H, e = pivots(N, s, p)
    k, t = s-len(J), s-len(H)
    w = z+t
    pairs = list(zip(basis(n), R))
    assert k == size(pairs, x, p, True) and w == size(pairs, x, p, False)
    assert 1 <= k <= w and abs(t-k) <= z
    rows = H+list(range(s, s+z))
    cols = J+list(range(s, s+z))
    data = {(i, j): R[(I+Z)[i]][(I+Z)[j]]
            for i, j in product(rows, cols) if i < s or j < s}
    data = {ij: (a-(L[ij[0]] if ij[0] == ij[1] else 0)) % p
            for ij, a in data.items()}
    stored = len(data) + k*len(J) + t*len(H)
    Q = k*(k+z)+t*(w-k)
    total = s*s+2*z*s
    assert stored+Q == total
    omitted = next(iter(c))
    v = [x[i] for i in I]
    assert stored-len(c[omitted])+s+Q-k == total
    for i in e:
        for j in cols:
            data[i, j] = dot(e[i], [data[h, j] for h in H], p)
    for i in range(s+z):
        for j in c:
            if j != omitted:
                data[i, j] = dot(c[j], [data[i, h] for h in J], p)
        # Use a full-support vector, without the last coefficient list.
        data[i, omitted] = -sum(v[j]*data[i, j] for j in range(s)
                                if j != omitted)*pow(v[omitted], -1, p) % p
    assert len(data) == total
    assert all((u+(L[i] if i == j else 0)) % p == R[(I+Z)[i]][(I+Z)[j]]
               for (i, j), u in data.items())
    return k, t, z


def inequalities():
    feasible = 0
    for d in range(1, 181):
        mx = 0
        for z in range((d-1)//2+1):
            for k in range(1, d+1):
                if k*(k+z) > d-z:
                    break
                for t in range(max(0, k-z), k+z+1):
                    w = t+z
                    Q = k*(k+z)+t*(w-k)
                    assert Q == k*k+t*t-k*t+z*(t+k) and Q >= t*w
                    if Q+z > d:
                        break
                    assert 2*w < d or w <= 2
                    if d <= 3:
                        assert w <= 1
                    feasible += 1
                    mx = max(mx, w)
        assert mx == (1 if d < 4 else 2 if d == 4 else (d-1)//2)
    print("Two nullities, feasible triples through dimension 180", feasible)


def main():
    rng = Random(811)
    tests = 0
    strict = set()
    for p, n in [(2, 2), (2, 3), (3, 2)]:
        for a in product(range(p), repeat=n*n):
            R = [a[i:i+n] for i in range(0, n*n, n)]
            for x in proj(n, p):
                k, t, z = check(R, x, p)
                tests += 1
                if t and t+z > k:
                    strict.add((k, t, z))
    for n in range(4, 14):
        for p in (2, 3, 11, 101):
            for _ in range(65):
                R = [[rng.randrange(p) for _ in range(n)] for _ in range(n)]
                x = [1]+[rng.randrange(p) for _ in range(1, n)]
                rng.shuffle(x)
                k, t, z = check(R, x, p)
                tests += 1
                if t and t+z > k:
                    strict.add((k, t, z))
    assert (1, 1, 1) in strict
    print("Two-block reconstructions", tests, "distinct strict refinements", len(strict))
    inequalities()


if __name__ == "__main__":
    main()
