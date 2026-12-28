"""Exact checks of the changing quotient in the class group formula.

The examples are modules, not claims of realizability as unramified
modules. Use cyclic group rings to impose the required power of z.
The direct matrices retain all coordinates of the regular action.
"""
from collections import Counter
from itertools import product
from math import comb
from random import Random

from layers import factors, valuation

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def row(d, *entries):
    a = [0]*d
    for i, x in entries:
        a[i] += x
    return a


def regular(p, t, s, a, l, counts):
    """Order H for sigma, N=p^s. Before W_N impose z^(HN)=1, a
    redundant relation on its cokernel. The mu part has coefficient
    ring (Z/p^a)[[T]]/(p^(a-1) T^l), induced under sigma.
    """
    H, N = p**t, p**s
    K = H*N
    r = t+s
    assert a >= 2 and 0 <= l <= K
    # Add a trivial-sigma mu factor of index one with z^N=1, a finite
    # permutation group of exponent p, and a free lattice of rank H+1.
    A, B = H*K, H*K+N
    C, D = B+H, B+2*H
    d = D+2
    u, v = 1+p**2, 1+p**3
    R = []

    def pos(i, j):
        return (i % H)*K + j % K

    for i in range(H):
        for j in range(K):
            R.append(row(d, (pos(i, j), p**a)))
            # p^(a-1) times (z-1)^l. When l=0, reduce every exponent.
            R.append(row(d, *((pos(i, j+k), p**(a-1)*(-1)**(l-k)*comb(l, k))
                              for k in range(l+1))))
            R.append(row(d, (pos(i+1, j+N), 1), (pos(i, j), -1)))
        R.append(row(d, (B+i, p)))
        R.append(row(d, (B+(i+1) % H, 1), (B+i, -1)))
        R.append(row(d, (C+(i+1) % H, u**N), (C+i, -1)))
    for j in range(N):
        R.append(row(d, (A+j, p)))
    R.append(row(d, (D, v**N-1)))
    # In the regular mu block the quotient before the inertia row has
    # K-l short and l long factors. This includes the finite T-torsion.
    base = [a-1]*(K-l)+[a]*l+[1]*(N+1)+[r+2, s+3]
    extra = [
        # One inertia group has h_w=H, y_w on the regular and free axes.
        [row(d, (D+1, H), (C, (u**K-1)//(u-1)), (D, (v**K-1)//(v-1)),
             *((pos(0, j), 1) for j in range(K)))],
        # Two relations with h_w=1. The second y_w is sigma invariant.
        [row(d, (D+1, 1)),
         row(d, (D+1, 1), *((pos(i, j), 1) for i in range(H) for j in range(N)))],
    ]
    for k, relations in enumerate(extra):
        lst = base.copy()
        # The norm vector is primitive. Modulo p it spans T^(K-1)
        # in the z-orbit, so the short factor is used if l < K.
        h = a if l == K else a-1
        lst.remove(h)
        if k == 0:
            lst.append(h+t)
        got = factors(R+relations, p, r+a+t+6)
        assert got == sorted(lst), (p, t, s, a, l, k, got, sorted(lst))
        counts["Smith"] += 1
        counts["dimension"] += d
        # Before the extra row the finite part contributes exactly l.
        assert sum(base) == (a-1)*K+l+N+1+(r+2)+(s+3)
        for e in range(1, 8):
            length = sum(min(e, h) for h in got)
            mu = H*min(e, a-1)+1
            c = l*(min(e, a)-min(e, a-1))+1+min(e, r+2)+min(e, s+3)
            c += min(e, h+t)*int(k == 0)-min(e, h)
            assert length == mu*N+c
            counts["lengths"] += 1


def inertia(counts):
    """Check the collection formula by multiplying lifts. Use a generally
    noncommuting pair of lifts of commuting quotient generators.
    """
    rng = Random(53393)
    for p, t in ((2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (5, 1)):
        H = p**t
        # Affine maps of a cyclic permutation lattice over Z/p^4.
        m, z = p**4, 1+p
        zero = (0,)*H

        def translation():
            return tuple(rng.randrange(m) for _ in range(H))

        def plus(x, y, s=1):
            return tuple((a+s*b) % m for a, b in zip(x, y))

        def act(i, j, x):
            a = pow(z, j, m)
            return tuple(a*x[(k-i) % H] % m for k in range(H))

        def prod(g, h):
            x, i, j = g
            y, k, l = h
            return plus(x, act(i, j, y)), (i+k) % H, j+l

        def power(g, n):
            w = (zero, 0, 0)
            for _ in range(n):
                w = prod(w, g)
            return w

        def difference(g, h):
            assert g[1:] == h[1:]
            return plus(g[0], h[0], -1)

        def series(n, x):
            a = (z**n-1)//(z-1)
            return tuple(a*u % m for u in x)

        for s, b, _ in product(range(4), range(t+1), range(4)):
            h, N = p**b, p**s
            u, v = (translation(), 1, 0), (translation(), 0, 1)
            # Inertia section obtained by conjugating the standard lifts.
            c = translation()
            sw = (plus(c, act(h, 0, c), -1), h % H, 0)
            zw = (plus(c, act(0, 1, c), -1), 0, 1)
            assert prod(sw, zw) == prod(zw, sw)
            actual = difference(prod(sw, power(zw, h*N)), power(prod(u, power(v, N)), h))
            y = difference(prod(v, u), prod(u, v))
            w = difference(sw, power(u, h))
            w = plus(w, act(h, 0, series(h*N, difference(zw, v))))
            for i in range(h):
                w = plus(w, act(i, 0, series(i*N, y)), -1)
            assert w == actual
            counts["inertia"] += 1


def cocycles(counts):
    """Hilbert 90 on the 2-power roots, the two classes of root ratios
    and the parity of the two corrections in the imaginary tower.
    """
    for j in range(2, 9):
        for k in range(j+1, j+6):
            m = 2**k
            g = 1+2**j
            degree = 2**(k-j)
            assert pow(g, degree, m) == 1 and pow(g, degree//2, m) != 1
            n = sum(pow(g, h, m) for h in range(degree)) % m
            assert valuation(n, 2, k) == k-j
            assert {x for x in range(m) if n*x % m == 0} == {(g-1)*x % m for x in range(m)}
            assert len({n*x % m for x in range(m)}) == 2**j
            assert {((1+m//2)*b+2*x) % m for b in (0, 1) for x in range(m//2)} == set(range(m))
            counts["cocycles"] += 1
    for c, branch in product(range(1, 101), ("ramified", "split", "inert")):
        if c % 2 and branch != "ramified":
            continue
        corrected = int(branch != "ramified")
        if branch == "ramified":
            # Valuations of real elements times a root or (1-zeta) times a root.
            vals = {(2*y+c*b) % 2 for b in (0, 1) for y in range(4)}
            corrected += int(1 not in vals)
        assert corrected == int(c % 2 == 0)
        counts["parities"] += 1


def characters(counts):
    """All cyclic layers past the exponent of an arbitrary finite part."""
    for p, exps in ((2, [1, 3]), (2, [2, 2, 1]), (3, [1, 2]), (5, [2])):
        T = [p**e for e in exps]
        for r in range(max(exps)+1, max(exps)+4):
            q = p**r
            rows, masks = set(), Counter()
            for b in product(*map(range, T)):
                vals = tuple((q//m)*x for m, x in zip(T, b))
                depth = min(valuation(x, p, r) for x in vals)
                t = r-depth
                # Find sigma with character value -1/p^t. Compare membership
                # in <sigma gamma^(p^(r-t))> with the kernel on every
                # point of C_(p^t) x C_(p^r).
                d = p**t
                if t:
                    i = next(i for i, x in enumerate(vals) if x and valuation(x, p, r) == depth)
                    c = -pow(vals[i]//p**depth, -1, d)
                    assert (c*vals[i]+p**depth) % q == 0
                graph = {(i % d, (i*p**depth) % q) for i in range(d)}
                assert graph == {(i, x) for i in range(d) for x in range(q)
                                 if (x-i*p**depth) % q == 0}
                if t:
                    assert (1, (p**(depth+1)) % q) not in graph
                masks[tuple(x % 2 for x in b) if p == 2 else ()] += 1
                rows.add(vals)
                counts["characters"] += 1
            assert len(rows) == p**sum(exps)
            assert len(set(masks.values())) == 1
            assert len(masks) == (2**len(exps) if p == 2 else 1)


def main():
    counts = Counter()
    for p, t, max_s in ((2, 0, 4), (2, 1, 3), (2, 2, 2), (3, 1, 2), (5, 1, 1)):
        for s in range(max_s+1):
            k = p**(s+t)
            for l in sorted({0, 1, k//2, k-1, k}):
                regular(p, t, s, 2+(s % 2), l, counts)
    inertia(counts)
    cocycles(counts)
    characters(counts)
    print("Changing quotients", *[k+"="+str(v) for k, v in sorted(counts.items())])


if __name__ == "__main__":
    main()
