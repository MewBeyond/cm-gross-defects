"""Norm obstructions from the full ten-column alternating restriction map.

Compute Smith exponents without choosing pencil coordinates. Check the
two independent depth tests, group and degree counts, and the distinction
between weak approximation and local cyclicity. No external packages.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import gcd, prod
from random import Random

import equivalent as pair
import layers
from octic import ident, inverse, mul

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def wedge(x, y):
    return [x[i]*y[j]-x[j]*y[i] for i, j in combinations(range(5), 2)]


def restrictions(M):
    return [wedge([1]+[s*x for x in e], [0]+[s*x for x in row])
            for e, row in zip(ident(4), M) for s in (1, -1)]


def knot(rows, N, p, r):
    eqs = rows + [wedge(w, v) for w in N for v in ident(5)]
    return layers.factors(eqs, p, r)


def projected(N, frames, p, r):
    if not frames:
        m = min((layers.valuation(x, p, r) for w in N for x in w[1:]), default=r)
        return [m, m] if m else []
    ans = []
    for plane in frames:
        m = min((layers.valuation(sum(x*y for x, y in zip(w[1:], column)), p, r)
                 for column in zip(*plane) for w in N), default=r)
        if m:
            ans.append(m)
    return sorted(ans)


def smith_tests():
    p = pair.p
    rng = Random(104321)
    seen = set()
    tests = 0
    for second, args in enumerate([(pair.T, pair.ALPHA, pair.A_GEN),
                                   (pair.B, pair.BETA, pair.B_GEN)]):
        M = pair.compute(*args, 8)[1]
        rows = restrictions(M)
        planes = layers.pencil(M, p, p**8, second)
        change = [a+b for a, b in zip(*planes)] if planes else ident(4)
        basis = inverse(change, p**8)
        for r in range(1, 9):
            q = p**r
            assert knot(rows, [], p, r) == [r, r]
            assert not knot(rows, ident(5), p, r)
            for a, b in product(range(r+1), repeat=2):
                # The dual basis detects the separate cut groups.
                depths = [a, a, b, b]
                N = [[1, 0, 0, 0, 0]] + [[0]+[x*p**j for x in row]
                                           for j, row in zip(depths, basis)]
                exp = sorted(x for x in ([a, b] if second else [min(a, b)]*2) if x)
                assert knot(rows, N, p, r) == exp == projected(N, planes, p, r)
                assert layers.factors(N, p, r) == sorted(x for x in depths if x)
                rank = sum(x > 0 for x in depths)
                seen.add((second, rank, len(exp), rank == 0 or bool(second and rank == 2)))
                tests += 1
            for _ in range(256):
                ranks = [rng.randrange(r+1) for _ in range(5)]
                N = []
                for _ in range(rng.randrange(1, 9)):
                    c = [rng.randrange(q)*p**j for j in ranks]
                    w = [c[0]] + [sum(u*v for u, v in zip(col, c[1:])) % q
                                  for col in zip(*basis)]
                    N.append(w)
                actual = knot(rows, N, p, r)
                assert actual == projected(N, planes, p, r)
                g = layers.factors(N, p, r)
                wedge_order = sum(i*x for i, x in enumerate(g[::-1]))
                weak = sum(actual) == wedge_order
                assert weak == (len(g) < 2 or
                                (second and len(g) == 2 and actual == g[:1]))
                seen.add((second, len(g), len(actual), weak))
                tests += 1
    assert all((side, i, 0, i < 2) in seen for i in range(5) for side in range(2))
    assert (1, 2, 1, True) in seen and (0, 4, 2, False) in seen
    print("Norm kernels at 101 through exponent 8:", tests, "presentations,",
          len(seen), "combinations of field, ranks and weak approximation")


def by_degree(p, n):
    return (prod(p**(n+i)-1 for i in range(1, 5)) //
            prod(p**i-1 for i in range(1, 5))) if n >= 0 else 0


def types(n, width=5, cap=None):
    if not n:
        yield ()
    elif width:
        for i in range(1, min(cap or n, n)+1):
            for rest in types(n-i, width-1, i):
                yield (i,)+rest


def epi(p, G, D):
    """Surjections by row choices in decreasing target exponent order."""
    val = 1
    for i, d in enumerate(D):
        t = sum(g >= d for g in G)
        if i >= t:
            return 0
        val *= (p**t-p**i)*p**(sum(min(d, g) for g in G)-t)
    return val


def num(p, G, D):
    value, left = divmod(epi(p, G, D), epi(p, D, D))
    assert not left
    return value

def orders():
    tests = 0
    for p in (2, 5, 101):
        limit = 15
        values = [1]+[0]*limit
        for i in range(5):
            for n in range(1, limit+1):
                values[n] += p**i*values[n-1]
        for n in range(limit+1):
            ambient = (n+1,)*5
            data = {g: num(p, ambient, g) for g in types(n)}
            assert sum(data.values()) == values[n] == by_degree(p, n)
            for a in range(n//2+2):
                for b in range(a+1):
                    D = tuple(i for i in (a, a, b, b) if i)
                    # Count intermediate kernels without fixing the larger one.
                    pairs = sum(k*num(p, g, D) for g, k in data.items())
                    assert pairs == num(p, ambient, D)*by_degree(p, n-sum(D))
                    tests += 1
        assert by_degree(p, -1) == 0 and by_degree(p, 0) == 1
        assert by_degree(p, 1) == (p**5-1)//(p-1)
    print("Degree counts by five Euler factors and all abelian types:",
          tests, "double counts through degree exponent", limit)


def weak_local(p, l):
    if not l:
        return 1, 1
    W = (p+1)*p**(4*l-1)
    tail = (p-1)*sum(Fraction(1, p**(3*j)) for j in range(1, l))
    tail += Fraction(1, p**(3*l-1))
    J = p**(4*l-1)*(p-3+4*tail)
    assert J.denominator == 1
    return W, J.numerator


def incidence():
    tests = 0
    for p in (5, 101):
        for b in range(1, 13):
            for l in range(13):
                a = b+l
                W, J = weak_local(p, l)
                G, D = (a, b), (b, b)
                assert W == num(p, (a,)*5, G)*num(p, G, D)//num(p, (a,)*5, D)
                if not l:
                    good = (p-3)*p**(a-1)
                else:
                    edge = 4*p**l
                    good = (J-edge)*p**b+edge*(p-1)*p**(b-1)
                    assert 0 < J < W
                    if l == 1:
                        assert W-J == 4*(p**3-p)
                assert 2*good == layers.count(p, a, b)
                tests += 1
        print("Unequal exponents, gap one, per plane at", p, weak_local(p, 1))
    print("Weak approximation and local cyclicity:", tests, "incidence identities")


def local_size(u, v, x, y, q, t):
    # Subgroup of Z/q x Z/t on (u,x),(v,y).
    index = gcd(q*t, q*x, q*y, t*u, t*v, u*y-v*x)
    size = q*t//index
    exponent = max(q//gcd(q, u, v), t//gcd(t, x, y))
    return size, exponent


def lines(p, l):
    yield from ((1, j) for j in range(p**l))
    yield from ((p*j, 1) for j in range(p**(l-1)))


def small_weak(p=5):
    """All normalized higher characters for a fixed plane, up to adding its low part.

    In this model the two slopes are 1 and 2. We test cyclicity
    from subgroup sizes, before using any depth or counting formula.
    """
    frames = ([[1, 0], [0, 1], [1, 1], [1, 2]],
              [[1, 0], [0, 1], [1, 2], [2, 1]])
    for l, b in ((1, 1), (1, 2), (2, 1)):
        a, q, t = l+b, p**(l+b), p**b
        change = [u+v for u, v in zip(*frames)]
        M = mul([u+[2*x for x in v] for u, v in zip(*frames)], inverse(change, q), q)
        for k in range(2):
            f, g = frames[::1-2*k]
            tests = Counter()
            vals = [(layers.vector(g, z, q), layers.vector(mul(M, g, q), z, q))
                    for z in product(range(p**l), repeat=2)]
            for h in lines(p, l):
                x = layers.vector(f, h, q)
                y = layers.vector(M, x, q)
                u = layers.vector(f, [0, 1] if h[0] == 1 else [1, 0], q)
                v = layers.vector(M, u, q)
                assert max(gcd(c, d, p) for c, d in zip(x, u)) == 1
                j = [i for i, z in enumerate(x) if z % p == 0]
                assert len(j) <= 1
                # A first coordinate which is a unit already gives
                # the full exponent. For gap one check every place.
                rows = range(4) if l == 1 else j
                for w, z in vals:
                    for A in range(p**l):
                        cyclic = True
                        for i in rows:
                            for s in (-1, 1):
                                m = t*A+s*(x[i]+t*w[i])
                                n = s*(y[i]+t*z[i])
                                size, exponent = local_size(m, n, s*u[i], s*v[i], q, t)
                                cyclic &= size == exponent
                        predicted = not j or gcd(A, w[j[0]], gcd(x[j[0]], p**l)) == gcd(x[j[0]], p**l)
                        assert cyclic == predicted
                        tests[cyclic] += 1
            W, J = weak_local(p, l)
            assert tests == {False: W-J, True: J}
        print("Split model, exponents", a, b, "per plane:", W, "weak,", J, "locally cyclic")


if __name__ == "__main__":
    smith_tests()
    orders()
    incidence()
    small_weak()
