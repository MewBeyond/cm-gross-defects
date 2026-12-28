"""Signatures, class group actions and the two Hilbert radicals.

Field calculations use exact intervals and arithmetic in an integral basis.
Finite examples check descent and stability. They do not use class field
theory as an algorithm to compute a class group.
"""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from random import Random

from dyadic import UNITS, mul
from geometry import rank

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def add(x, y):
    return x[0]+y[0], x[1]+y[1]


def neg(x):
    return -x[1], -x[0]


def times(x, y):
    bounds = [a*b for a in x for b in y]
    return min(bounds), max(bounds)


def root(x):
    D = 2**52
    a, b = (isqrt(int(D**2*z)) for z in x)
    return Fraction(a, D), Fraction(b+1, D)


def eval_at(v, t):
    x = (0, 0)
    for a in reversed(v):
        x = add(times(x, t), (a, a))
    return x


def sign(x):
    assert x[0] > 0 or x[1] < 0
    return int(x[1] < 0)


def signatures(counts):
    w = root((2, 2))
    s = root((21, 21))
    z = [times((Fraction(1, 2),)*2, add((1, 1), t)) for t in (s, neg(s))]
    u, v = root(add((2, 2), w)), root(add((2, 2), neg(w)))
    for n, roots in ((1, [(0, 0)]), (2, [w, neg(w)]), (4, [u, neg(u), v, neg(v)])):
        b = 2*n//min(n, 2)
        rows = [[1]*(2*n)]
        for x in UNITS[n]:
            row = [sign(add(eval_at(x[:n], t), times(a, eval_at(x[n:], t))))
                   for t in roots for a in z]
            rows.append(row)
            counts["real"] += len(row)
        assert all(sum(row[i:i+b]) % 2 == 0 for row in rows for i in range(0, 2*n, b))
        assert rank(rows, 2*n, 2) == 2*n-min(n, 2)
        # The dyadic generator is positive everywhere.
        assert all(not sign(add((2, 2), neg(t))) for t in roots)


def radicals(counts):
    # Norms to Q and the two sign labels.
    w = root((2, 2))
    signs = []
    for a in (1, -1):
        f = (5, a*4, 0, 0)
        assert mul(2, f, (5, -a*4, 0, 0)) == (-7, 0, 0, 0)
        signs.append([sign(eval_at(f[:2], t)) for t in (w, neg(w))])
        # Solve y^2 + y = 1 +/- t, with t^2=2. Check both residue roots
        # and all lifting steps, without a local-field library.
        for c in (0, 1):
            y = (c, 1, 1, 0)
            h = (1, a, 0, 0)
            for k in range(1, 41):
                q = 2**k
                diff = tuple(u+v-z for u, v, z in zip(mul(2, y, y), y, h))
                assert not any(x % q for x in diff)
                sq = tuple(2*x+int(i == 0) for i, x in enumerate(y))
                assert mul(2, sq, sq, 4*q) == tuple(x % (4*q) for x in f)
                y = tuple(x+q*((d//q) % 2) for x, d in zip(y, diff))
                counts["Hensel"] += 1
    assert signs == [[0, 1], [1, 0]]


def blocks(counts):
    rng = Random(295711)
    for n, m in product((1, 2, 4, 8, 16, 32), (2, 4, 8, 16, 32)):
        h, N = min(n, m), max(n, m)
        t = m//h
        freq = Counter()
        masks = range(2**(2*n)) if n <= 4 else [0, 2**(2*n)-1]+[rng.getrandbits(2*n) for _ in range(200)]
        for mask in masks:
            def full(d):
                return [j for j in range(min(d, m))
                        if all((mask >> (2*(i % n)+e)) & 1
                               for i in range(j, d, min(d, m)) for e in (0, 1))]

            x, y = full(n), full(N)
            assert y == full(2*N)
            assert sorted(i+k*h for i in x for k in range(t)) == y
            # The generator acts by adding n modulo m. Represent (g-1)
            # on the selected basis. It must have one cokernel per orbit.
            a = [[int(i == k)-int((i+n) % m == k) for k in y] for i in y]
            assert len(y)-rank(a, len(y), 2) == len(x)
            assert len(y) == t*len(x)
            freq[len(x)] += 1
            counts["bits"] += 1
        if n <= 4:
            from math import comb
            assert all(freq[k] == comb(h, k)*(2**(2*n//h)-1)**(h-k) for k in range(h+1))


def action(counts):
    rng = Random(498762)
    # Check non-free finite groups and action matrices of mixed exponents.
    for _ in range(60):
        exps = [rng.randrange(1, 5) for _ in range(3)]
        mods = [2**e for e in exps]
        A = list(product(*map(range, mods)))
        rows = [[rng.randrange(8)*2**max(1, i-j) for j in exps] for i in exps]

        def g(v):
            return tuple((x+sum(a*b for a, b in zip(row, v))) % m
                         for x, m, row in zip(v, mods, rows))

        assert len(set(map(g, A))) == len(A)
        Y = set()
        for v in A:
            w = g(g(v))
            assert all((x-y) % min(m, 4) == 0 for x, y, m in zip(v, w, mods))
            Y.add(tuple((x+y) % m for x, y, m in zip(v, w, mods)))
            counts["norms"] += 1
        assert Y == {tuple(2*x % m for x, m in zip(v, mods)) for v in A}
    # Each Jordan length is cut off at the orbit length. Test directly
    # that equality of consecutive dimensions forces stabilization.
    for d in range(1, 90):
        for j in range(8):
            t = 2**j
            def g(x):
                return (x ^ (x << 1)) % 2**d

            images = []
            for i in range(d):
                x = 1 << i
                for _ in range(t):
                    x = g(x)
                images.append(x ^ (1 << i))
            assert images == [((1 << i) << t) % 2**d for i in range(d)]
            assert sum(x == 0 for x in images) == min(d, t)
            assert (min(d, 2*t) == min(d, t)) == (not any(images))
            counts["Jordan"] += 1


def main():
    counts = Counter()
    signatures(counts)
    radicals(counts)
    blocks(counts)
    action(counts)
    print("Full dyadic classes", *[k+"="+str(v) for k, v in sorted(counts.items())])


if __name__ == "__main__":
    main()
