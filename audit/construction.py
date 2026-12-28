"""Independent finite-field construction and symbolic bookkeeping.

The sparse polynomial check uses the integral identities before any
specialization. Growth is tested by building the actual vectors.
"""
from itertools import product
from random import Random

from geometry import axpy, basis, eqs, image, ker, rank, size

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


class Poly(dict):
    """Sparse polynomial ring Z[k,r,z,b,u]."""

    def __init__(self, a):
        if isinstance(a, int):
            super().__init__({(): a} if a else {})
        elif isinstance(a, str):
            super().__init__({(a,): 1})
        else:
            super().__init__((m, c) for m, c in a.items() if c)

    def __add__(self, other):
        d = dict(self)
        for m, c in Poly(other).items():
            d[m] = d.get(m, 0)+c
        return Poly(d)

    def __neg__(self):
        return Poly({m: -c for m, c in self.items()})

    def __sub__(self, other):
        return self + (-Poly(other))

    def __mul__(self, other):
        d = {}
        for m, c in self.items():
            for n, e in Poly(other).items():
                t = tuple(sorted(m+n))
                d[t] = d.get(t, 0) + c*e
        return Poly(d)

    __rmul__ = __mul__
    __radd__ = __add__


def need(b, k):
    return b*(2**k-1)+k


def symbolic():
    k, r, z, b, u = map(Poly, "krzbu")
    s = k+r
    total = (s+z)*s
    assert total-(s+z)*r-r*k == k*(k+z)
    assert total-(s+z)*r-r*(k-1) == s+k*(k+z-1)
    assert total-(s+z)*r-r*(k-1)-s == k*(k+z-1)
    q = k*(k+z)
    assert (q+b)+(k*(k+z-1)+u) == (q+b+u)+q-k
    for d0 in range(7, 5000):
        j = (d0-1)//2
        assert 3 <= j and d0 <= 2*j+2 < j*j
    assert b*(2*u-1)+k+1+k == 2*(b*(u-1)+k)+b+1
    assert (k-1)*(u-1)+k == (k-1)*u+1
    a, b, c, d, v = map(Poly, "abcdv")
    assert (2*b*v+a-d)*(2*b*v+a-d) - (a-d)*(a-d) - 4*b*c == 4*b*(b*v*v+(a-d)*v-c)
    assert (a+d)*(a+d)-4*(a*d-b*c) == (a-d)*(a-d)+4*b*c
    assert [need(k-1, k) for k in range(1, 6)] == [1, 5, 17, 49, 129]
    assert [[need(k-1, i) for i in reversed(range(k))] for k in range(2, 6)] == [
        [2, 0], [8, 3, 0], [24, 11, 4, 0], [64, 31, 14, 5, 0]]
    print("Symbolic identities for three costs, reservation, threshold and discriminant passed")


def grow(pairs, n, k, b, p):
    assert len(pairs) >= need(b, k) and len(pairs)+k <= n+b+1
    undecided = list(range(len(pairs)))
    chosen, cuts = [], []
    while len(chosen) < k:
        left = k-len(chosen)
        keep = need(b, left-1)
        reserve = undecided[:keep]
        equations = cuts + [r for i in reserve for r in pairs[i]]
        candidates = ker(equations, n, p)
        assert len(candidates) > len(chosen)
        x = next(x for x in candidates if rank(chosen+[x], n, p) > len(chosen))
        chosen.append(x)
        for i in undecided[keep:]:
            pair = pairs[i]
            a, c = image(pair, x, p)
            if not (a or c):
                a = 1
            cuts.append(tuple((a*v-c*u) % p for u, v in zip(*pair)))
        undecided = reserve
        assert n-rank(cuts, n, p)+b+1 >= len(reserve)+k
        assert all(not any(image(pairs[i], y, p)) for i in reserve for y in chosen)
    assert rank(chosen, n, p) == k
    assert all(rank([image(pair, v, p) for v in chosen], 2, p) <= 1 for pair in pairs)
    return chosen


def see(pairs, vectors, p):
    assert len(pairs) < p
    v = vectors[0]
    for i, pair in enumerate(pairs):
        if any(image(pair, v, p)):
            continue
        y = next((x for x in vectors if any(image(pair, x, p))), None)
        if y is None:
            continue
        required = [pair]+[q for q in pairs[:i] if any(image(q, v, p))]
        v = next(w for t in range(1, p) if any(w := axpy(v, t, y, p))
                 and all(any(image(q, w, p)) for q in required))
    assert all(any(image(q, v, p)) or not any(any(image(q, w, p)) for w in vectors)
               for q in pairs)
    return v


def construct():
    rng = Random(761)
    count = 0
    for b in range(4):
        for k in range(1, 5):
            for extra, dim, p in product((0, 2), (0, 1), (2, 3, 59)):
                m = need(b, k)+extra
                n = m+k-b-1+dim
                pairs = [tuple(tuple(rng.randrange(p) for _ in range(n)) for _ in range(2))
                         for _ in range(m)]
                vs = grow(pairs, n, k, b, p)
                if p > m:
                    x = see(pairs, vs, p)
                    assert any(x) and size(pairs, x, p) >= k
                count += 1
    for d in (5, 6, 8, 17, 18, 49):
        p = 67
        k = max(k for k in range(2, 6) if need(k-1, k) <= d)
        r = (d-1)//2
        for rows in (basis(d), [tuple(rng.randrange(p) for _ in range(d)) for _ in range(d)]):
            pairs = list(zip(basis(d), rows))
            vs = grow(pairs, d, k, k-1, p)
            x = see(pairs, vs, p)
            y = next(y for y in vs if rank([x, y], d, p) == 2)
            for a in range(p):
                v = axpy(x, a, y, p)
                # Every loss of dimension on the original space requires
                # a place to vanish which did not vanish at x.
                if all(not any(image(q, x, p)) or any(image(q, v, p)) for q in pairs):
                    assert all(not any(sum(c*t for c, t in zip(row, u)) % p
                                       for row in eqs(pairs, v, p)) for u in vs)
            # Find a silent direction and descend inside its exact fibre.
            x0 = ker([z for pair in pairs[:r] for z in pair], d, p)[0]
            assert size(pairs, x0, p, False) >= r
            while size(pairs, x0, p) > 1:
                cut = next(pair for pair in pairs if any(image(pair, x0, p)))
                ys = ker(eqs(pairs, x0, p)+list(cut), d, p)
                z = see(pairs, ys, p)
                assert size(pairs, z, p)+1 == size(pairs, x0, p)
                x0 = z
            assert size(pairs, x0, p, False) >= r
            count += 1
    print("Constructed spaces", count, "including all thresholds through 49")


def reconstruct():
    rng = Random(21613)
    p = 101
    count = 0
    for s in range(1, 11):
        for k in range(1, s+1):
            for z in range(4):
                # Produce a matrix rank s-k with a known full-support relation.
                t, r = s+z, s-k
                first = [tuple(rng.randrange(p) for _ in range(t)) for _ in range(r)]
                if rank(first, t, p) != r:
                    first = basis(t)[:r]
                coeffs = [tuple(rng.randrange(p) for _ in range(r)) for _ in range(k-1)]
                slopes = [rng.randrange(p) for _ in range(s)]
                v = [rng.randrange(1, p) for _ in range(s)]
                cols = first + [tuple(sum(c[j]*first[j][i] for j in range(r)) % p
                                      for i in range(t)) for c in coeffs]
                last = tuple(-sum(v[j]*cols[j][i] for j in range(s-1))*pow(v[-1], -1, p) % p
                             for i in range(t))
                cols.append(last)
                m = list(zip(*cols))
                assert all(sum(x*y for x, y in zip(v, row)) % p == 0 for row in m)
                assert rank(m, s, p) == r
                b = [[(m[i][j]+slopes[j]*(i == j)) % p for j in range(s)] for i in range(t)]
                assert all(sum(x*y for x, y in zip(v, row)) % p ==
                           (v[i]*slopes[i] % p if i < s else 0) for i, row in enumerate(b))
                assert t*s-t*r-r*k == k*(k+z)
                assert t*s-t*r-r*(k-1)-s == k*(k+z-1)
                count += 1
    print("Rectangular reconstructions", count)


def flips():
    # A transitive cyclic permutation group already suffices with all flips.
    count = 0
    for d in range(1, 12):
        tests = []
        differences = []
        for shift in range(d):
            v = [int((j+shift) % d == i) for i, j in product(range(d), repeat=2)]
            tests.append(v)
            for i in range(d):
                w = [-x if r//d == i else x for r, x in enumerate(v)]
                t = [a-b for a, b in zip(v, w)]
                assert t.count(2) == 1 and t.count(0) == d*d-1
                differences.append(t)
                count += 1
        assert rank(tests, d*d, 101) == d and rank(differences, d*d, 101) == d*d
    print("Signed single-entry isolations", count)


if __name__ == "__main__":
    symbolic()
    reconstruct()
    flips()
    construct()
