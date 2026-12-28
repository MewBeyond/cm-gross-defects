"""Tests for the joint laws. Exact finite experiments, without sampling error.

The local models below are modules with specified character maps.
They are used to check the calculations, not to simulate number fields.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import product, combinations, combinations_with_replacement
from math import prod
from random import Random

from detection import coin
from layers import factors, valuation
from octic import det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def transitions(p, h, b):
    # A rank k matrix has a full rank factorization, unique up to GL(k).
    row = []
    for k in range(h, -1, -1):
        num = prod((p**h-p**i)*(p**(h+b)-p**i) for i in range(k))
        den = prod(p**k-p**i for i in range(k))
        row.append(Q(num, den*p**(h*(h+b))))
    assert sum(row) == 1 and all(z > 0 for z in row)
    assert row[h] == Q(1, p**(h*(h+b)))
    return row


def law(p, r, t, b):
    rows = [transitions(p, h, b) for h in range(t+1)]
    out = Counter({((0,)*t, t): Q(1)})
    for _ in range(r):
        step = Counter()
        for (s, h), mass in out.items():
            for k, prob in enumerate(rows[h]):
                step[tuple(x+int(i < k) for i, x in enumerate(s)), k] += mass*prob
        out = step
    result = Counter()
    for (s, _), mass in out.items():
        result[s] += mass
    assert sum(result.values()) == 1
    return result


def minors(A, p, r):
    # Compute all determinantal ideals on arbitrary integral lifts.
    m, n = len(A), len(A[0])
    x, v = [], 0
    for k in range(1, m+1):
        d = min(valuation(det([[row[j] for j in cols] for row in rows]), p, k*r)
                for rows in combinations(A, k) for cols in combinations(range(n), k))
        h = min(d-v, r)
        x.append(h)
        if h == r:
            x += [r]*(m-k)
            break
        v = d
    return tuple(reversed(x))


def enumeration():
    count = 0
    for p, t, b, r in [(2, 3, 0, 1), (2, 2, 0, 3), (2, 2, 1, 2), (3, 2, 0, 2),
                       (3, 2, 2, 1), (2, 3, 1, 1), (5, 1, 1, 3)]:
        n = t+b
        expected = law(p, r, t, b)
        seen = Counter()
        for x in product(range(p**r), repeat=t*n):
            A = [list(x[i:i+n]) for i in range(0, len(x), n)]
            seen[minors(A, p, r)] += 1
        den = p**(r*t*n)
        assert seen == {s: den*mass for s, mass in expected.items()}
        count += den
    print("Matrix distributions from minors", count)


def pgf():
    count = tail = 0
    for p, t, b in product((2, 3, 7), range(5), range(4)):
        r = 7
        mass = law(p, r, t, b)
        dist = Counter()
        for s, prob in mass.items():
            dist[sum(s)] += prob
        polynomial = [Q(1)]+[Q(0)]*(r-1)
        for i in range(1, t+1):
            z = Q(1, p**(b+i))
            polynomial = [(1-z)*sum(polynomial[l-k]*z**k for k in range(l+1))
                          for l in range(r)]
        assert all(polynomial[i] == dist[i] for i in range(r))
        count += r
        # Compare the joint tails with the exact changing-state recurrence.
        for n in combinations_with_replacement(range(r+1), t):
            h = [sum(x >= i for x in n) for i in range(1, r+1)]
            exponent = sum(k*(k+b) for k in h)
            assert exponent == sum((2*i+1+b)*m for i, m in enumerate(reversed(n)))
            tail += 1
    print("Length coefficients", count, "joint tail exponents", tail)


def large_local(n, g):
    # A minus vector has blocks (z_j, Y_j) subject to sum Y_j=0.
    # The plus trace at the g split pairs projects to the g standard axes.
    # Columns are the plus scalar, n marks and the first n-1 blocks of Y.
    d = 1+n+g*(n-1)
    def unit(i):
        return [int(i == j) for j in range(d)]
    places = []
    for j in range(n):
        z = unit(1+j)
        Y = [unit(1+n+g*j+i) if j < n-1 else
             [-int(k > n and (k-n-1) % g == i) for k in range(d)] for i in range(g)]
        if j >= g:
            places.append([unit(0), z] + Y)
        else:
            for sign in (1, -1):
                block = [row[:] for row in Y]
                block[j][0] = sign
                places.append([z] + block)
    return places


def chart():
    """Compare the entire local quotient to a rectangular matrix and one cap."""
    rng = Random(831123)
    checks = ties = 0
    for p in (3, 5):
        for n in range(1, 6):
            for g in range(n+1):
                H = n-g
                u = max(0, H-1)
                m = min(g, n-1)
                A = large_local(n, g)
                for r in range(1, 6):
                    q = p**r
                    for k in range(12):
                        z = [1 + p*rng.randrange(q//p) for _ in range(n)]
                        Y = [[rng.randrange(q)*p**rng.randrange(r+1) % q
                              for _ in range(g)] for _ in range(n-1)]
                        T = [list(row) for row in zip(*Y)]
                        lengths = (factors(T, p, r) if T else [r]*(n-1))
                        assert len(lengths) >= u and m+u == n-1
                        assert not u or lengths[-u:] == [r]*u
                        for a in (0, p**(k % r)):
                            cap = valuation(a, p, r)
                            x = [a] + z + sum(Y, [])
                            actual = coin(p, r, (0,)*len(x), A, x, 0)
                            expected = tuple(min(cap, h) for h in reversed(lengths) if cap)
                            assert actual == expected
                            ties += int(len(actual) > 1 and actual[0] == actual[1])
                            checks += 1
    print("Full local charts", checks, "including", ties, "ties at the largest exponent")


def boxes():
    checks = weights = 0
    # At a nonzero pivot of valuation d < a, a uniform lift of the
    # lower block must give the uniform complement divided by p^a.
    for p, a, d in ((2, 1, 0), (2, 2, 1), (3, 2, 0), (3, 2, 1)):
        r = a+2
        freq = Counter()
        for x, y, z, w in product(range(p**2), repeat=4):
            h = p**a
            A = [[p**d+h*x, h*y], [h*z, h*w]]
            f, v = minors(A, p, r)
            assert v == d and f >= a
            freq[f-a] += 1
            checks += 1
        assert freq == {s[0]: p**8*mass for s, mass in law(p, 2, 1, 0).items()}
    # Exact fibre sizes for each vanishing block of the incidence projection.
    for p, r, b in ((2, 4, 3), (3, 2, 4), (5, 2, 2)):
        q = p**r
        for z in range(q):
            freq = Counter(tuple(z*y % q for y in Y)
                           for Y in product(range(q), repeat=b-1))
            h = p**(valuation(z, p, r)*(b-1))
            assert set(freq.values()) == {h} and len(freq)*h == q**(b-1)
            weights += sum(freq.values())
    print("Matrix cosets", checks, "marked vectors", weights)


def gap_sums():
    checks = 0
    for p, H, t, eta in product((2, 3), range(5), range(4), (0, 1)):
        u = max(0, H-1)
        b = abs(H-1)
        N = t+u
        r = 4
        mass = law(p, r, t, b)
        caps = [Q(int(a == r)) if eta == 0 else
                (Q(p-1, p**(a+1)) if a < r else Q(1, p**r)) for a in range(r+1)]
        exact = Counter()
        for s, v in mass.items():
            for a, w in enumerate(caps):
                exact[tuple(min(h, a) for h in (r,)*u+s)] += v*w
        assert sum(exact.values()) == 1
        all_tails = Counter()
        for s, prob in exact.items():
            for m in product(*(range(i+1) for i in s)):
                all_tails[tuple(sorted(m, reverse=True))] += prob
        tails = Counter()
        prices = [0]+[eta+max(0, j-u)*(max(0, j-u)+b) for j in range(1, N+1)]
        for back in combinations_with_replacement(range(r+1), N):
            m = back[::-1]
            test = lambda s: all(a >= v for a, v in zip(s, m))
            tails[m] = sum(v for s, v in exact.items() if test(s))
            assert tails[m] == sum(v for s, v in mass.items() if test((r,)*u+s))*Q(
                1, p**(eta*(m or (0,))[0]))
            gaps = [a-c for a, c in zip((r,)+m, m+(0,))]
            assert sum(gaps) == r and min(gaps) >= 0
            cost = sum(x*y for x, y in zip(prices, gaps))
            assert cost == eta*(m or (0,))[0] + sum(
                (2*i+1+b)*n for i, n in enumerate(m[u:]))
            assert sum(m) == sum(j*v for j, v in enumerate(gaps))
            checks += 1
        for power in range(1, 4):
            y = p**power
            weights = lambda s: prod(y**h-y**(h-1) if h else 1 for h in s)
            # Multivariate summation by parts, including ties of thresholds.
            assert sum(y**sum(s)*v for s, v in exact.items()) == sum(
                weights(s)*v for s, v in all_tails.items())
            # Independent polynomial multiplication over the exact gap weights.
            poly = [Q(1)]+[Q(0)]*r
            for j, c in enumerate(prices):
                ratio = Q(y**j, p**c)
                poly = [sum(poly[i-k]*ratio**k for k in range(i+1)) for i in range(r+1)]
            assert poly[r] == sum(Q(y**sum(s), p**sum(
                h*(prices[i+1]-prices[i]) for i, h in enumerate(s))) for s in tails)
    print("Joint thresholds and weighted gaps", checks)


if __name__ == "__main__":
    enumeration()
    pgf()
    chart()
    boxes()
    gap_sums()
