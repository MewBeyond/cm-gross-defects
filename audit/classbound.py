"""An unconditional class-number bound for the two fields.

The only real powers used in the Euler-product estimate are bounded
by integer sixth powers. All equality and inequality tests are exact.
"""
from fractions import Fraction as Q
from itertools import product
from math import isqrt

from equivalent import F, B, B_GEN
from octic import value, norm, derivative

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

D = 337657
PREC = 10**9
GENERATORS = {
    (2, 0): [-2, 1], (17, 7): [7, -1], (17, 15): [25, -11, 1],
    (23, 6): [-49, 30, -3], (23, 17): [19, -10, 1],
    (31, 22): [-15, 10, -1], (37, 9): [9, -1], (37, 24): [-21, 11, -1],
    (43, 29): [15, -2], (47, 24): [-33, 20, -2], (53, 5): [-5, 1],
}
NINE = [-83, 67, -15, 1]


def primes(n):
    return [p for p in range(2, n+1) if all(p % a for a in range(2, isqrt(p)+1))]


def roots(p):
    return [i for i in range(p) if value(F, i) % p == 0]


def mul(a, b):
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            c[i+j] += x*y
    return c


def rem(a, b, p):
    assert b[-1] == 1
    n = len(b)-1
    c = a + [0]*n
    for i in range(len(a)-1, -1, -1):
        for j, x in enumerate(b):
            c[i+j] -= c[i+n]*x
    return [x % p for x in c[:n]]


def ordinary():
    assert norm(F, derivative(F)) == D == 59**2 * 97
    assert {59, 97, 101} <= set(primes(101))
    assert 24**2*97 < 256**2 <= 24**2*D < (55*256)**2
    assert {(q, t) for q in primes(54) for t in roots(q)} == GENERATORS.keys()
    for (q, t), a in GENERATORS.items():
        assert value(a, t) % q == 0 and abs(norm(F, a)) == q
    # Only 2,3,5,7 can have a prime of residue degree at least two in range.
    assert [x % 2 for x in F] == [0, 1, 0, 1, 1]
    for q in (5, 7):
        assert not any(not any(rem(F, [a, b, 1], q)) for a, b in product(range(q), repeat=2))
    assert abs(norm(F, NINE)) == 9
    assert [x % 3 for x in F] == [x % 3 for x in mul([2, 1, 1], [2, 2, 1])]
    for g in ([2, 1, 1], [2, 2, 1]):
        assert all(value(g, x) % 3 for x in range(3))
        # The quadratic character of -D(theta) is negative at each of these primes.
        u = rem([-x for x in B], g, 3)
        u = rem(mul(u, u), g, 3)
        assert rem(mul(u, u), g, 3) == [2, 0]
    print("Real field: Minkowski bound < 55,", len(GENERATORS), "linear factors checked")


def relative():
    assert norm(F, B) == 97
    # Check the two completions at 2 independently.
    assert [a % 4 for a in F] == [0, 3, 2, 3, 1]
    g = [3, 2, 3, 1]
    assert (value(g, 0) * value(g, 1)) % 2 == 1
    assert rem(F, g, 4) == [0]*3
    assert -B[0] % 4 == 3
    assert rem([-x for x in B], g, 4) == [1, 1, 2]
    assert not any(rem(mul(list(x), list(x)), g, 4) == [1, 1, 2]
                   for x in product(range(2), repeat=3))
    # Noncube test for the first 101-primary generator of the second field.
    q, t, b = 31, 22, 5
    assert value(F, t) % q == (value(B, t)+b*b) % q == 0
    assert value(derivative(F), t) % q and 2*b % q
    h, pi = B_GEN[0]
    x, y = value(pi[:4], t), b*value(pi[4:], t)
    assert (h, (x+y) % q, (x-y) % q) == (24, 22, 24)
    ratio = (x+y)*pow(x-y, -1, q) % q
    assert (ratio, pow(ratio, (q-1)//3, q)) == (19, 25)
    print("Three finite ramified primes, noncube at 31 with tenth power 25")


def interval(n):
    """An enclosure of n^(-7/6)."""
    a, b = 0, PREC+1
    while a+1 < b:
        c = (a+b)//2
        if c**6*n**7 <= PREC**6:
            a = c
        else:
            b = c
    assert a**6*n**7 <= PREC**6 < b**6*n**7
    return Q(a, PREC), Q(b, PREC)


def euler():
    partial = sum(interval(n)[1] for n in range(1, 65))
    assert partial + 3 < Q(33, 5)
    z = Q(33, 5)**4
    total = [0, 0, 0]
    for q in primes(997):
        lo, hi = interval(q)
        z *= (1-lo)**4
        if q == 2:
            continue
        if q == 3:
            z /= (1+lo**2)**2
            continue
        ts = roots(q)
        z /= (1-hi**2)**((4-len(ts))//2)
        for t in ts:
            k = pow(-value(B, t), (q-1)//2, q)
            assert k in (0, 1, q-1)
            total[0 if not k else 1 if k == 1 else 2] += 1
            z /= (1 if not k else 1-hi if k == 1 else 1+lo)
    assert total == [1, 82, 81]
    assert Q(1890, 1000) < z < Q(1891, 1000) < 2
    assert 91568**2 == D*4**4*97
    pi = Q(314, 100)
    assert 91568/pi**2 < Q(23, 5)**6
    assert 2*91568/(2*pi)**4 < 118
    assert 118*Q(23, 5)*2 < 1086 < 12*101
    print("Euler corrections through 997, linear symbols (0,1,-1)", total)
    print("Upper enclosure in (1.890, 1.891), relative class number < 1086")


def main():
    ordinary()
    relative()
    euler()


if __name__ == "__main__":
    main()
