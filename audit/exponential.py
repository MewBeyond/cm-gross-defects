"""Paired spectra and evaluation budgets. Arithmetic checks in finite rings.

The linear tests concern the selected coordinate forms in the proof, not
a numerical test of algebraic independence or the Schanuel hypothesis.
"""
from itertools import combinations
from math import comb, factorial

from geometry import basis, rank

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def candidates(s, k, q):
    return {(a, b, c) for a in range(q, s+1)
            for b in range(q-k, s)
            for c in range(s+q-k, a+b+1)}


def by_bounds(triples):
    return {(e, u) for e in triples for u in triples
            if 0 <= u[0]-e[0] <= u[2]-e[2] and 0 <= u[1]-e[1] <= u[2]-e[2]}


def by_slots(s, k, q):
    """Count independent labels shared by both lists or used in a difference."""
    result = {}
    for a in range(s-q+1):
        for b in range(s-q+k-a):
            for h in range(s-q+k-a-b):
                e = (s-a, s-1-b, 2*s-1-a-b-h)
                for r in range(a+1):
                    for t in range(b+1):
                        for m in range(min(r, t)+1):
                            for l in range(h+1):
                                # Cancel a common label against a difference first.
                                if l*m:
                                    continue
                                u = e[0]+r, e[1]+t, e[2]+r+t-m+l
                                assert (e, u) not in result
                                result[e, u] = r, t, m, l
    return result


def linear_test(s, e, u, data):
    """Check the three ranks after supplying arbitrary subsets of the outputs."""
    a, b, c = e
    r, t, m, l = data
    h = a+b-c
    g = u[2]-c
    assert 0 <= h <= min(a, b)
    n = u[2]
    free = basis(n)
    z = (0,)*n
    outputs = free[c:]
    slopes = free[:a] + outputs[:r] + [z]*(s-a-r)
    paired = [tuple(3*x+y for x, y in zip(free[i], outputs[-1-i] if i < l else z))
              for i in range(h)]
    vector = paired + free[a:c] + outputs[:m] + outputs[r:r+t-m] + [z]*(s-b-t)
    assert len(slopes) == len(vector) == s
    assert len(outputs) == g
    tests = 0
    for rows, cheap, full in zip([slopes, vector, slopes+vector], e, u, strict=True):
        for j in range(g+1):
            # Keep the already supplied independent coordinates fixed.
            minimum = min(rank(rows+list(given), n, 65537)-j
                          for given in combinations(outputs, j))
            assert minimum == max(cheap, full-j)
            tests += comb(g, j)
    return tests


def spectra():
    pairs = labs = cells = tests = 0
    for s in range(1, 16):
        for k in range(1, s+1):
            for q in range(k*k, s+1):
                # Include all intermediate prices, even if no such stratum exists.
                cells += 1
                d = s-q+k-1
                triples = candidates(s, k, q)
                assert len(triples) == comb(d+3, 3)-comb(k+1, 3)
                slots = by_slots(s, k, q)
                assert slots.keys() == by_bounds(triples)
                if (s, k, q) == (4, 2, 4):
                    P, U, V = (4, 2, 6), (4, 3, 6), (4, 3, 7)
                    assert sorted(slots) == [(P, P), (P, V), (U, U), (U, V), (V, V)]
                pairs += len(slots)
                if s <= 6:
                    for (e, u), data in slots.items():
                        tests += linear_test(s, e, u, data)
                        labs += 1
    print("Exponential presentations: shapes, paired spectra", cells, pairs)
    print("Linear models and supplied-output rank checks", labs, tests)

def term(a, n, d, p, q):
    v = 1
    while d % p == 0:
        v *= p
        d //= p
    x = a**n
    assert x % v == 0
    return (x//v)*pow(d, -1, q) % q


def exp(a, p, k):
    # At two v(a)>=2. For odd p, n-v(n!) >= n/2.
    q = p**k
    assert a % (4 if p == 2 else p) == 0
    return (1+sum(term(a, n, factorial(n), p, q) for n in range(1, 2*k))) % q


def log1(u, p, k):
    q = p**k
    assert (u-1) % (4 if p == 2 else p) == 0
    return -sum(term(1-u, n, n, p, q) for n in range(1, 2*k)) % q


def series():
    count = 0
    for p in (2, 3, 5, 101, 509, 1619, 479599):
        for k in (4, 8, 14):
            q = p**k
            for u in range(1, 27):
                if u % p == 0:
                    continue
                m = 2 if p == 2 else p-1
                v = pow(u, m, q)
                z = log1(v, p, k)
                assert exp(z, p, k) == v
                assert log1(exp(z, p, k), p, k) == z
                b = p*p*(3*u+1)
                assert exp(z+b, p, k) == exp(b, p, k)*v % q
                assert log1(v*exp(b, p, k) % q, p, k) == (z+b) % q
                assert exp(-3*z, p, k) == pow(v, -3, q)
                count += 1
    print("Power reductions and local exponential/logarithm round trips", count)


if __name__ == "__main__":
    spectra()
    series()
