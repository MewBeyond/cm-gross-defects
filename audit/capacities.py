"""Rank strata with nonuniform local degrees.

Compute tableaux coefficients by two independent recursions. Test the
normal differential at explicit marked matrices by the original equations
for rank and marking, in a field with more elements than the sizes used.
"""
from functools import lru_cache
from itertools import combinations_with_replacement, permutations, product
from math import gcd
from random import Random

from geometry import dot, ker, rank, rref

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

P = 1000000007


@lru_cache(None)
def split_sum(bounds, total):
    if not bounds:
        return ((),) if total == 0 else ()
    return tuple((a,)+b for a in range(max(0, total-sum(bounds[1:])), min(bounds[0], total)+1)
                 for b in split_sum(bounds[1:], total-a))


@lru_cache(None)
def matrices(rows, cols):
    if not rows:
        return int(not any(cols))
    return sum(matrices(rows[1:], tuple(sorted(c-a for c, a in zip(cols, part))))
               for part in split_sum(cols, rows[0]))


def alternant(shape, weight):
    """Expand the determinant. Its products count nonnegative matrices."""
    total = 0
    for p in permutations(range(len(shape))):
        sizes = tuple(sorted(shape[i]-i+j for i, j in enumerate(p)))
        if sizes[0] >= 0:
            inversions = sum(a > b for i, a in enumerate(p) for b in p[i+1:])
            total += (-1)**inversions*matrices(sizes, weight)
    return total


@lru_cache(None)
def tableaux(shape, weight):
    if not weight:
        return int(not any(shape))
    # Strip the largest symbol, at most one occurrence per column.
    bounds = tuple(t-u for t, u in zip(shape, shape[1:]+(0,)))
    return sum(tableaux(tuple(t-a for t, a in zip(shape, v)), weight[:-1])
               for v in split_sum(bounds, weight[-1]))


def coefficients():
    choices = checks = finite = count_one = 0
    for s in range(1, 6):
        for f in combinations_with_replacement(range(5), s):
            n = sum(f)
            if n > 11:
                continue
            for k in range(1, min(s, 4)+1):
                for m in range(1, n//k+1):
                    if m > 4:
                        continue
                    ok = sum(min(m, t) for t in f) >= k*m
                    index = 0
                    weights = {tuple(sorted(w)) for w in product(*(range(t+1) for t in f))
                               if sum(w) >= k*m}
                    for w in weights:
                        for seq in combinations_with_replacement(range(m, sum(w)-(k-1)*m+1), k):
                            if sum(seq) != sum(w):
                                continue
                            nu = seq[::-1]
                            a = alternant(nu, w)
                            assert a == tableaux(nu, w)
                            index = gcd(index, a)
                            if n == k*m:
                                finite += 1
                                count_one += a == 1
                            checks += 1
                    assert bool(index) == ok
                    if sum(t >= m for t in f) >= k:
                        assert index == 1
                    choices += 1
    assert alternant((3, 3), (2, 2, 2)) == 1
    assert matrices((3, 3), (2, 2, 2)) == 7
    assert matrices((2, 4), (2, 2, 2)) == 6
    assert sum(min(t, 5) for t in [9, 1, 1, 1, 1]) == 9
    assert sum(min(t, 5) for t in [5, 5, 1, 1, 1]) == 13
    print("Index and degree tests:", choices, "profiles,", checks,
          "coefficients,", finite, "finite cases with", count_one, "of degree one")


def transpose(A, n):
    return [[v[i] for v in A] for i in range(n)]


def test(f, t, k, m, rng):
    n, s, U = sum(f), len(f), sum(f)-t
    r, q = s-k, s-k+m
    z = q-t
    V = s-1
    D = n-k*m+k-1
    assert z >= 0 and all(f[j] for j in range(t))
    # Form the Jacobian of rank and marking for a dense example.
    X = [[pow(j+1, i, P) for i in range(k)] for j in range(s)]
    A = ker(transpose(X, k), s, P)
    assert len(A) == r
    # Include all derivatives internal to each block and the fixed slope columns.
    dirs = [(j, [rng.randrange(P) for _ in range(q)]) for j in range(s)
            for _ in range(f[j]-(j < t))]
    dirs.extend((j, [-int(i == j) for i in range(q)]) for j in range(t))
    assert len(dirs) == n
    Y = [[rng.randrange(P) for _ in range(m)] for _ in range(q)]
    B = ker(transpose(Y, m), q, P)
    assert len(B) == r
    M2 = [[dot(b, a, P**2) for a in transpose(A, s)] for b in transpose(B, q)]
    M = [[a % P for a in row] for row in M2]
    assert len(M) == q and rank(M, s, P) == r and all(sum(v) % P == 0 for v in M)
    # Independent frames from elimination, without the original X,Y.
    right = ker(M, s, P)
    left = ker(transpose(M, s), q, P)
    assert len(right) == k and len(left) == m
    normal = [[dot(y, v, P)*x[j] % P for j, v in dirs]+[0]*V for y in left for x in right]
    assert rank(normal, n+V, P) == k*m
    marking = [[v[i] for j, v in dirs]+M[i][1:] for i in range(q)]
    tangent = ker(normal+marking, n+V, P)
    assert len(tangent) == D
    assert rank([x[:n] for x in tangent], n, P) == n-k*m
    assert rank([x[:U] for x in tangent], U, P) == min(U, n-k*m)
    assert rank([x[:U]+x[n:] for x in tangent], U+V, P) == D
    for v in tangent[:2]:
        dM = [[sum(c*w[i] for c, (j, w) in zip(v, dirs) if j == a) % P
               for a in range(s)] for i in range(q)]
        # Lift the entire kernel modulo P^2. Solve for its correction.
        for x in right:
            rhs = [(-dot(w, x, P)) % P for w in dM]
            rows, pivots = rref([a+[b] for a, b in zip(M, rhs)], s, P)
            dx = [0]*s
            for j, w in zip(pivots, rows):
                dx[j] = w[s]
            assert [dot(a, dx, P) for a in M] == rhs
            # Eliminate the constant residual A*x/P of the integer representatives.
            rows, pivots = rref([list(a)+[-(dot(a, x, P**2)//P)] for a in A], s, P)
            lift = list(x)
            for j, w in zip(pivots, rows):
                lift[j] += P*w[s]
            assert all(dot(row, lift, P**2) == 0 for row in M2)
            assert all(dot([a+P*b for a, b in zip(row, drow)],
                           [a+P*b for a, b in zip(lift, dx)], P**2) == 0
                       for row, drow in zip(M2, dM))
        assert all((sum(w)+dot(row[1:], v[n:], P)) % P == 0 for w, row in zip(dM, M))

    count = 0
    checklist = set()
    for alpha in range(min(U, n-k*m)+1):
        for beta in range(min(t, n-k*m-alpha)+1):
            for gamma in range(min(V, D-alpha-beta)+1):
                for omega in range(min(t-beta, V-gamma, D-alpha-beta-gamma)+1):
                    count += 1
                    checklist.add((alpha, beta, gamma, omega))
    assert {U+V-a-c for a, b, c, w in checklist} == set(range(z+(k-1)*m, U+V+1))
    # Check a generic linear slice of each of several different types.
    slices = sorted(checklist)
    selected = rng.sample(slices, min(4, len(slices)))
    for a, b, c, w in selected:
        rows = []
        for length, cols in [(a, range(U)), (b, range(n)),
                             (c, (*range(U), *range(n, n+V))), (w, range(n+V))]:
            for _ in range(length):
                rows.append([rng.randrange(P) if j in cols else 0 for j in range(n+V)])
        affine = ker(rows, n+V, P)
        assert len(affine) == n+V-(a+b+c+w)
        assert rank([x[:U] for x in affine], U, P) == U-a
        assert rank([x[:n] for x in affine], n, P) == n-a-b
        assert rank([x[:U]+x[n:] for x in affine], U+V, P) == U+V-a-c
        assert len(ker(normal+marking+rows, n+V, P)) == D-a-b-c-w
    return len(selected), count


def charts():
    rng = Random(918325)
    used = cuts = loss = 0
    for s in range(1, 7):
        for t, k, m in product(range(s+1), range(1, s+1), range(5)):
            if s-k+m < t:
                continue
            for b in range(3):
                f = [int(j < t)+(rng.randrange(4) if b else 0) for j in range(s)]
                if sum(min(m, a) for a in f) < k*m:
                    continue
                c, l = test(f, t, k, m, rng)
                cuts += c
                loss += l
                used += 1
    print("Block Jacobians", used, "linear slices", cuts, "four-degree profiles", loss)


if __name__ == "__main__":
    coefficients()
    charts()
