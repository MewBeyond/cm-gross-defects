"""Exhaustive subgroup checks for the two-prime class formula.

Generate open subgroups using integral Hermite bases and torsion lifts.
Use a unimodular change before the two projections. This does not split
off their common kernel when enumerating the subgroups.
"""
from collections import Counter
from itertools import combinations, product
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def ordp(p, x):
    assert x
    n = 0
    while x % p == 0:
        x //= p
        n += 1
    return n


def vp(p, x, cap):
    return min(ordp(p, x), cap) if x else cap


def hermite(p, r, k):
    """All sublattices of index p^k given by a basis of rows."""
    if r == 1:
        yield [(p**k,)]
        return
    for j in range(k+1):
        q = p**j
        for base in hermite(p, r-1, k-j):
            for zs in product(range(q), repeat=r-1):
                yield [row+(z,) for row, z in zip(base, zs)]+[(0,)*(r-1)+(q,)]


def subgroups(p, r, b, n):
    # The last entry is a lift in D_b. The final row spans the torsion
    # intersection (zero when h=b).
    for h in range(min(b, n)+1):
        for rows in hermite(p, r, n-h):
            for zs in product(range(p**h), repeat=r):
                yield [v+(z,) for v, z in zip(rows, zs)]+[(0,)*r+(p**h,)], b-h


def compose(A, B):
    cols = list(zip(*B))
    return [tuple(sum(i*j for i, j in zip(a, c)) for c in cols) for a in A]


def classdata(p, c, R):
    cols = [(sum(v[:-1]), sum(v[:-1])+p**c*v[0]) for v in R]
    # Determinant index, then the two ordinary residue degrees.
    idx = min(ordp(p, det) for ((x, y), (u, v)) in combinations(cols, 2)
              if (det := x*v-y*u))
    s = min(ordp(p, x) for x, y in cols if x)
    t = min(ordp(p, y) for x, y in cols if y)
    # Along each axis the kernel is obtained by eliminating the
    # other coordinate with the least nonzero pivot.
    for V, val, other in ((cols, t, s), ([(y, x) for x, y in cols], s, t)):
        x, y = next((x, y) for x, y in V if y and ordp(p, y) == val)
        axis = min(ordp(p, z) for u, v in V if (z := y*u-x*v))-val
        assert axis-other == idx-s-t >= 0
    return idx-s-t, idx-c, s, t


def phi(p, a):
    return (p-1)*p**(a-1) if a else 1


def planes(p, c, m, a):
    result = max(0, m-c-a+1)*phi(p, a)
    z, odd = divmod(m+c-a, 2)
    if not odd and 0 <= z < c and z <= m:
        result += p**(m-z)
    return result


def common(p, d, b, n):
    """Index series for Z_p^(d-1) plus D_b."""
    v = [p**((d-1)*k) if k <= b else 0 for k in range(n+1)]
    for i in range(d-1):
        for k in range(1, n+1):
            v[k] += v[k-1]*p**i
    return v


def counts(p, d, b, c, n):
    W = common(p, d, b, n)
    return Counter({a: sum(p**(2*j)*W[j]*planes(p, c, n-j, a)
                           for j in range(n+1)) for a in range(n+c+1)})


def compare(p, d, b, c, n):
    seen = Counter()
    for R, bt in subgroups(p, d+1, b, n):
        a, m, s, t = classdata(p, c, R)
        assert 0 <= m <= n and 0 <= a <= n+c
        seen[a] += 1
    assert seen == counts(p, d, b, c, n)
    return sum(seen.values())


def transitions(p, d, b, c, n):
    steps = 0
    for R, bt in subgroups(p, d+1, b, n):
        a, m, s, t = classdata(p, c, R)
        if a > 3:
            continue
        minimal = Counter()
        for k in range(max(2, a)+1):
            for T, _ in subgroups(p, d+1, bt, k):
                f, l, u, v = classdata(p, c, compose(T, R))
                dm, ds, dt = l-m, u-s, v-t
                assert min(ds, dt) >= 0 and max(ds, dt) <= dm <= k
                # Direct action on the two prime generators, both ways.
                sizes = {max(0, f-(k-i)) for i in (ds, dt)}
                norms = {max(0, a-i) for i in (ds, dt)}
                assert sizes == {a-min(a, k-dm+max(ds, dt))}
                assert norms == {max(0, a-max(ds, dt))}
                if sizes == {0}:
                    assert k >= a
                    if k == a:
                        minimal[f] += 1
                steps += 1
        assert minimal == {i: p**(2*i)*num for i, num in
                           enumerate(common(p, d, bt, a)) if num}
    return steps


def cyclic(r):
    groups = Counter()
    q = 2**r
    # Quotient by target automorphisms, including pure torsion at r=1.
    for x, y, e in product(range(q), range(q), (0, q//2)):
        if x % 2 == y % 2 == e % 2 == 0:
            continue
        h = vp(2, e, r)
        s, t = min(vp(2, x, r), h), min(vp(2, y, r), h)
        groups[h-s-t] += 1
    want = [6, 1] if r == 1 else [6]+[3*2**a for a in range(1, r-1)]+[q, q//2]
    assert groups == {i: y*(q//2) for i, y in enumerate(want)}
    return sum(groups.values())//(q//2)


def generating(p, d, b, c, n):
    """Check the bivariate series as polynomials by clearing denominators."""
    out = [counts(p, d, b, c, k) for k in range(n+1)]
    for k, data in enumerate(out):
        if (p, d, c, b) == (2, 1, 0, 1):
            assert data == {a: (5*(k-a)+1)*phi(2, a) for a in range(k+1)}
        for a in range(c+k+1):
            if k >= a+c:
                assert planes(p, c, k, a) == (k-a-c+1)*phi(p, a)
    for y in range(n+c+2):
        v = [sum(mult*y**a for a, mult in data.items()) for data in out]
        if y == 1:
            assert v == common(p, d+2, b, n)
        for slope in [1, 1, p*y]+[p**i for i in range(2, d+1)]:
            v = [v[0]]+[u-slope*w for w, u in zip(v, v[1:])]
        rhs = [0]*(n+1)
        for j in range(b+1):
            m = p**((d+1)*j)
            for z in range(c+1):
                poly = [1, -y] if z == c else [1, -2, 1]
                for i, val in enumerate(poly):
                    if j+z+i <= n:
                        rhs[j+z+i] += m*val*y**(c-z)
        assert v == rhs
    return (n+1)*(n+c+2)


def slopes(p, d, b, c):
    """Check the limiting pgfs and the leading critical moment."""
    x = Q(1, p**d)
    if d == 1:
        def limiting(u):
            weights = sum((p*u)**j for j in range(b+1))
            total = sum(p**j for j in range(b+1))
            return ((1-x)*weights/total *
                    (x**c*u**(2*c)*(1-x)/(1-x*u)**2 +
                     sum(x**z*u**(2*z) for z in range(c))))
    else:
        def limiting(y):
            g = x**c*(1-x*y)/(1-x)**2+sum(x**z*y**(c-z) for z in range(c))
            return g*(1-x)*(1-p*x)/(1-p*x*y)
    assert limiting(Q(1)) == 1
    u, n = Q(1, 2), 46
    data = counts(p, d, b, c, n)
    test = sum(num*u**(n+c-a if d == 1 else a) for a, num in data.items())
    assert abs(test/sum(data.values())-limiting(u)) < Q(1, 10**8)
    if d >= 2:
        y = p**(d-1)
        num = x**c*(1-x*y)/(1-x)**2+sum(x**z*y**(c-z) for z in range(c))
        lead = (1-x)*(1-p*x)*num

        def moment(k):
            v = counts(p, d, b, c, k)
            return Q(sum(num*y**a for a, num in v.items()), sum(v.values()))

        assert abs((moment(n+1)-moment(n))/lead-1) < Q(1, 10**8)


if __name__ == "__main__":
    total = step = powers = 0
    for p, d, b, cap in [(2, 1, 1, 7), (2, 1, 3, 5), (3, 1, 0, 5),
                         (3, 1, 1, 5), (2, 2, 1, 5), (2, 3, 0, 4),
                         (3, 2, 0, 4), (2, 2, 2, 4)]:
        for c in range(4):
            total += sum(compare(p, d, b, c, k) for k in range(cap+1))
            powers += generating(p, d, b, c, 14)
            slopes(p, d, b, c)
            if d <= 2:
                step += transitions(p, d, b, c, 1 if d == 2 or p == 3 else 2)
    print("Two primes: open subgroups", total, "nested pairs", step,
          "cyclic quotients", sum(cyclic(r) for r in range(1, 9)))
    print("Two primes: series coefficients at integer values", powers,
          "limit checks", 32)
