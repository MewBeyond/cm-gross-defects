"""Prime divisors of the completion index.

Check small partitions by corner recursion, the compression identity by
residue classes, and much larger witnesses using the integer beta numbers.
"""
from collections import Counter
from math import gcd, isqrt

from odd import corners, shapes

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def primes(n):
    return [p for p in range(2, n+1) if all(p % t for t in range(2, isqrt(p)+1))]


def entry(k, p):
    if k < p-1:
        r = isqrt(p-1)
        return max(k*k, r*r+(k-r)*p)
    b, u = divmod(k, p-1)
    return (u+1)*p**(b+1)-2*p+1


def ordp(x, p):
    assert x > 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def factorial_v(x, p):
    s = 0
    while x:
        x //= p
        s += x
    return s


def beta_v(b, p):
    n = sum(b)-len(b)*(len(b)-1)//2
    return (factorial_v(n, p) - sum(factorial_v(x, p) for x in b)
            + sum(ordp(x-y, p) for i, x in enumerate(b) for y in b[:i]))


def witness(k, p, a):
    """Threshold with valuation at most a in the stated stable range."""
    m = k-(p-1)*a
    assert a >= 0 and m > 0
    if a:
        assert k >= (2*a+1)*(p-1)+1+(p == 2)
    n = entry(m, p)
    if k < p-1:
        r = isqrt(p-1)
        if n == k*k:
            return list(range(k, 2*k))
        return list(range(k, k+r))+list(range(p, p+k-r))
    b = list(range(p-1, 2*p-2))
    e, rem = 2, n-(p-1)**2
    start = 3 if p == 2 else 2
    while rem > 0:
        h = p**e
        t = (n//h) % p
        if start <= e < start+a:
            t += p
        if start < e <= start+a:
            t -= 1
        assert 0 <= t < h and b[-1]+t < h
        b = [z+t for z in b]+list(range(h, h+t))
        rem -= t*h
        e += 1
    assert rem == 0
    return b


def bounds(s, k, p):
    """Independently compress the occupied sites in each residue class."""
    l = len(s)
    b = [x+i for i, x in enumerate(reversed(s))]
    assert sum(x >= l for x in b) == k
    n = sum(s)
    P, old, charges = p, b, 0
    while P <= max(b[-1], n):
        c = Counter(x % P for x in b)
        z = sorted(r+P*j for r, u in c.items() for j in range(u))
        size = sum(z)-l*(l-1)//2
        t, rem = divmod(sum(z)-sum(old), P//p)
        if P > p:
            assert rem == 0 and t >= 0
            assert sum(x >= l for x in z) <= sum(x >= l for x in old)+t
        assert n % P == size % P and 0 <= size <= n
        assert sum(x >= l for x in z)**2 <= size
        charges += size//P
        P *= p
        old = z
    assert ordp(corners(s), p) == charges
    assert n >= entry(k, p) or charges
    m = k-(p-1)*charges
    if m >= p-1:
        assert n >= entry(m, p)


def all_shapes(n, m=None):
    if n == 0:
        yield ()
        return
    for t in range(1, min(m or n, n)+1):
        for v in all_shapes(n-t, t):
            yield (t,)+v


def audit():
    c, z = 0, 0
    for n in range(1, 29):
        for s in all_shapes(n):
            k = sum(x >= i+1 for i, x in enumerate(s))
            for p in [2, 3, 5, 7, 11]:
                bounds(s, k, p)
            c += 1
    print("All partitions through 28", c, "compression checks", 5*c)
    corners.cache_clear()
    for k in range(2, 6):
        g = 0
        first = {}
        tests = primes(k*k)
        for n in range(k*k, entry(k, 2)+1):
            for s in shapes(k, k, n, n):
                g = gcd(g, corners(s))
                z += 1
            for p in tests:
                if g % p:
                    first.setdefault(p, n)
                if p == 2 and k >= 5 and n >= entry(k-1, p):
                    assert ordp(g, p) == int(n < entry(k, p))
        assert g == 1 and first == {p: entry(k, p) for p in tests}
        corners.cache_clear()
    print("Full index by corners", z, "square witnesses through 5")
    bcount, comp = 0, 0
    for k in range(1, 65):
        for p in primes(79):
            assert entry(k, p) <= entry(k, 2)
            if p >= 3:
                assert entry(k, p) <= entry(k, 3)
            for a in range(33):
                if a and k < (2*a+1)*(p-1)+1+(p == 2):
                    break
                b = witness(k, p, a)
                assert len(b) == len(set(b)) == k and b[0] >= k
                assert sum(b)-k*(k-1)//2 == entry(k-(p-1)*a, p)
                assert beta_v(b, p) == a
                bcount += 1
    for p in primes(66049):
        for k in range(1, 258):
            assert entry(k, p) <= entry(k, 3 if p > 2 else 2) <= entry(k, 2)
            comp += 1
    print("Beta witnesses", bcount, "threshold comparisons", comp)
    assert [entry(8, p) for p in (2, 3, 5, 7)] == [509, 238, 116, 134]
    assert entry(7, 2) == 253
    assert entry(7, 3) == 157
    assert entry(6, 3) == 76


if __name__ == "__main__":
    audit()
