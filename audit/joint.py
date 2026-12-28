"""Two kernel dimensions with a common free diagonal.

Compute pushforward degrees by a signed determinant before sorting.
Compare their gcd with tableau counts obtained by the corner recursion.
"""
from fractions import Fraction
from itertools import permutations
from math import factorial, gcd

from odd import corners, hook_count, odd_shapes, shapes, valuation

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def powers(m, n):
    if not m:
        if not n:
            yield ()
        return
    for i in range(n+1):
        for tail in powers(m-1, n-i):
            yield (i,)+tail


def signed_degree(v, n):
    num = 0
    for p in permutations(range(len(v))):
        a = [v[i]+j+1 for i, j in enumerate(p)]
        if min(a) < 0:
            continue
        s = sum(x > y for i, x in enumerate(p) for y in p[i+1:])
        term = Fraction((-1)**s*factorial(n))
        for x in a:
            term /= factorial(x)
        assert term.denominator == 1
        num += term.numerator
    return num


def check(k, t, z):
    h = t+z
    price = k*(k+z)+t*(t+z-k)
    b = k*(k-1)//2+(h-k)*(h-k-1)//2
    assert abs(k-t) <= z and h >= k and h <= 4
    assert price == k*(k+z)+t*h-k*t
    u = w = 0
    checks = 0
    for n in range(price, price+5):
        realized = set()
        for a in powers(h, n-price+b):
            v = [x+(z if i < k else -z) for i, x in enumerate(a)]
            degree = signed_degree(v, n)
            checks += 1
            if not degree:
                assert len(v) > len(set(v))
                continue
            u = gcd(u, degree)
            shape = tuple(i+1+x for i, x in enumerate(sorted(v, reverse=True)))
            assert sum(shape) == n and abs(degree) == corners(shape)
            realized.add(shape)
        expect = {s for s in shapes(h, t, n, n) if s[k-1] >= k+z}
        assert realized == expect
        for a in expect:
            w = gcd(w, hook_count(a))
        assert w == u
    return checks


def run():
    tests = sum(check(k, t, z) for z in range(4) for t in range(5-z)
                for k in range(1, t+z+1) if abs(k-t) <= z)
    print("Flag pushforwards", tests)
    cases = 0
    for k in range(1, 5):
        h = k+1
        threshold = 2**(k+2)-4
        for n in range(h*h-1, threshold+1):
            odd = {a for a in odd_shapes(h, k, n) if a[k-1] >= k+1}
            assert bool(odd) == (n == threshold)
            assert all(valuation(a) == 0 for a in odd)
            cases += 1
    assert corners((3, 3, 2)) == 42
    for k in range(1, 33):
        inc = [0]+[4*2**i for i in range(k)]
        shape = tuple(a+k-2*i for i, a in enumerate(inc))[::-1]
        assert shape[-1] == k and shape[-2] >= k+1
        assert sum(shape) == 2**(k+2)-4 and valuation(shape) == 0
    print("Square minus one box", cases, "degrees and 32 odd witnesses")


if __name__ == "__main__":
    run()
