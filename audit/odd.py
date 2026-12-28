"""Checks on the index and the first odd coefficient.

Use the corner recursion for small tableaux, independent hook counts,
a characteristic-two determinant expansion and large binary valuations.
"""
from functools import cache
from math import factorial, gcd, prod

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def threshold(r, z):
    B = 1
    while B < z+3:
        B *= 2
    return z+1+B*(2**(r-1)-1)


def shapes(k, lo, hi, size):
    if not k:
        if not size:
            yield ()
        return
    for a in range(lo, min(hi, size-lo*(k-1))+1):
        for rest in shapes(k-1, lo, a, size-a):
            yield (a,)+rest


@cache
def corners(s):
    if not s or s[0] == 0:
        return 1
    return sum(corners(s[:j]+(a-1,)+s[j+1:]) for j, a in enumerate(s)
               if a > (s[j+1] if j+1 < len(s) else 0))


def hook_count(s):
    lengths = [a-j+sum(b >= j for b in s[i:])
               for i, a in enumerate(s) for j in range(1, a+1)]
    f, rem = divmod(factorial(sum(s)), prod(lengths))
    assert rem == 0
    return f


def odd_shapes(r, m, size):
    # The alternant is tracked in orbits of monomials with distinct exponents.
    # One move adds a digit to any exponent. A collision has coefficient zero.
    terms = {tuple(range(r))}
    powers = [2**i for i in range(size.bit_length()) if size >> i & 1]
    for j, d in enumerate(powers):
        nxt = set()
        for t in terms:
            for i, a in enumerate(t):
                if a+d in t:
                    continue
                v = tuple(sorted(t[:i]+(a+d,)+t[i+1:]))
                if sum(x < m for x in v) <= len(powers)-j-1:
                    nxt.symmetric_difference_update((v,))
        terms = nxt
    return {tuple(e-i for i, e in enumerate(t))[::-1] for t in terms if min(t) >= m}


def valuation(t):
    # The dimension determinant, evaluated by the two-adic factorial formula.
    h = [v+i for i, v in enumerate(t[::-1])]
    size = sum(t)
    v = size-size.bit_count()-sum(a-a.bit_count() for a in h)
    for i, a in enumerate(h):
        for b in h[:i]:
            n = a-b
            assert n > 0
            v += (n & -n).bit_length()-1
    return v


def run():
    counts = 0
    results = []
    for r, z in [(1, 3), (2, 0), (2, 1), (2, 2), (3, 0), (3, 1),
                 (3, 2), (4, 0), (4, 1), (5, 0)]:
        m = r+z
        table = {}
        g = 0
        for u in range(r*m, threshold(r, z)+1):
            odd = set()
            for s in shapes(r, m, u, u):
                f = corners(s)
                assert f == hook_count(s)
                assert valuation(s) == (f & -f).bit_length()-1
                if f % 2:
                    odd.add(s)
                g = gcd(g, f)
                counts += 1
            assert odd == odd_shapes(r, m, u)
            assert bool(g % 2) == (u == threshold(r, z))
            table[u] = g
        if z == 0:
            results.append((r, table[r*r], table[u-1], u, g))
        corners.cache_clear()
    assert results[:3] == [(2, 2, 2, 5, 1), (3, 42, 6, 13, 1), (4, 24024, 2, 29, 1)]
    print("Small shapes", counts, "indices at square, before threshold and at threshold", results)
    tested = 0
    for r in range(1, 33):
        for z in range(64):
            B = 2**((z+2).bit_length())
            inc = [z+1]+[B*2**i for i in range(r-1)]
            exps = [r-1-i+v for i, v in enumerate(inc)]
            shape = tuple(v-i for i, v in enumerate(exps))[::-1]
            assert shape[-1] == r+z and sum(shape) == threshold(r, z)
            assert valuation(shape) == 0
            assert threshold(r, z) <= (r+z-1)*(2**r-1)+r
            tested += 1
    print("Odd witnesses through 32 rows and 63 extra constraints", tested)


if __name__ == "__main__":
    run()
