"""Direct group transfers for unequal inertia and arbitrary nested layers.

The first examples are finite class-two groups with signed inertia. Enumerate
all nested pairs of subgroups in the three-dimensional quotient, and compute
the transfer on each generator from a right transversal. A second test
allows noncentral derived groups. These are group models, not new fields.
"""
from itertools import product
from random import Random

from capitulation import compose, inv, power
from geometry import basis, rank
from layers import factors

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def rem(M, v):
    x, y, z = v
    a, b, c = M[0]
    d, e = M[1][1:]
    i, x = divmod(x, a)
    j, y = divmod(y-i*b, d)
    return x, y, (z-i*c-j*e) % M[2][2]


def subgroups(p, t):
    q = p**t
    for i, j, k in product(range(t+1), repeat=3):
        a, d, f = p**i, p**j, p**k
        for b, c, e in product(range(d), range(f), range(f)):
            M = ((a, b, c), (0, d, e), (0, 0, f))
            if all(not any(rem(M, v)) for v in [(q, 0, 0), (0, q, 0)]):
                yield M, i+j+k


def reps(S, T, order):
    # Canonical representatives of S/T are still in S.
    z = (0, 0, 0)
    out = {z}
    for g in S:
        # Use the successive sums instead of finding a simultaneous basis.
        nxt = set(out)
        a = z
        while True:
            a = rem(T, (a[0]+g[0], a[1]+g[1], a[2]+g[2]))
            if a in out:
                break
            nxt.update(rem(T, (x+a[0], y+a[1], w+a[2])) for x, y, w in out)
        out = nxt
    assert len(out) == order
    return out


# The alternating pairing on the last four coordinates is
# x*k' + y*l' - k*x' - l*y'. A one-sided cocycle gives an
# associative product with exactly this commutator.
def times(g, h, q, d):
    a, x, y, k, l, z = g
    b, u, v, m, n, w = h
    return ((a+b) % q, (x+u) % q, (y+v) % q, (k+m) % q, (l+n) % q,
            (z+w+x*m+y*n) % d)


def direct(g, transversal, T, q, d):
    v = (0,)*6
    for a, x, y in transversal:
        u = times((a, x, y, 0, 0, 0), g, q, d)
        b, r, s = rem(T, u[:3])
        assert (b, r, s) in transversal
        w = times(u, (-b, -r, -s, 0, 0, 0), q, d)
        assert not any(rem(T, w[:3]))
        v = times(v, w, q, d)
    # The kernel over the upper field must have additive law.
    assert not any(rem(T, v[:3]))
    n = len(transversal)
    a, x, y, k, l, z = g
    central = n*z + n*(n-1)//2*(x*k+y*l)
    assert v == tuple(n*i % q for i in g[:5])+(central % d,)
    return v


def flags(p, t):
    assert p > 2 and t in (1, 2)
    q = p**t
    lattices = list(subgroups(p, t))
    assert len(lattices) == (2*(2+p+p*p) if t == 1 else {3: 445, 5: 2607}[p])
    raw = [(1, 0, 0, 0), (0, 1, 0, 0), (1, 1, 1, 0), (1, -1, 0, 1)]
    inertia = [(1,)+tuple(sign*x for x in v) for v in raw for sign in (1, -1)]
    assert rank(inertia, 5, p) == 5
    tests = mixed = nonzero = cyclo = 0
    for T, nt in lattices:
        def level(u):
            return next(i for i in range(t+1)
                        if not any(rem(T, tuple(p**i*x for x in u[:3]))))
        levels = [level(u) for u in inertia]
        # The commutator group survives to the smaller of the levels
        # allowed by inertia and by commutativity over the upper layer.
        u = max(i for i in range(t+1)
                if all(not x % p**i for r in T for x in r[1:]))
        h = min(min(levels), u)
        d = p**h
        N = [tuple(p**i*x for x in v)+(0,) for i, v in zip(levels, inertia)]
        assert all(all(not a % d for a in row) for row in N)
        R = N + [(0, 0, 0, 0, 0, d)]
        size = sum(factors(R, p, t))
        # Independent size by ranks in the two graded pieces.
        low = [v for i, v in zip(levels, inertia) if i < t]
        sizeN = sum(5-rank([v for i, v in zip(levels, inertia) if i < j], 5, p)
                    for j in range(1, t+1))
        assert size == sizeN+h
        target = factors(T, p, t)
        exp = max([0]+target)
        assert max(levels) == exp
        for S, ns in lattices:
            if ns > nt or any(any(rem(S, g)) for g in T):
                continue
            m = nt-ns
            cosets = reps(S, T, p**m)
            B = [r+(0, 0) for r in S]+basis(5)[3:]
            vectors = [direct(g, cosets, T, q, d)
                       for g in [x+(0,) for x in B]+[basis(6)[5]]]
            # Compare orders after multiplication by each power of p.
            # This determines every elementary divisor, including the exponent.
            lengths = []
            for j in range(t+1):
                got = size-sum(factors(R + [[p**j*x for x in w] for w in vectors], p, t))
                if m+j >= t:
                    z = 0
                elif m+j == 0:
                    z = sizeN-nt
                else:
                    z = rank(low+B, 5, p)-rank(low, 5, p)
                assert got == z+max(0, h-m-j)
                assert (got == 0) == (z == 0)
                lengths.append(got)
            if min(levels) == exp:
                assert lengths.index(0) == max(0, exp-m)
            if all(not row[0] % p**exp for row in T):
                rs = [0]*(3-len(factors(S, p, t)))+factors(S, p, t)
                for j, val in enumerate(lengths):
                    assert val == sum(max(0, exp-m-j-r) for r in rs+[0, 0])+max(0, u-m-j)
                assert (lengths[0] == 0) == (ns <= nt-exp)
                cyclo += 1
            tests += 1
            mixed += min(levels) != max(levels)
            nonzero += bool(m and lengths[0])
    print("Prime", p, "level", t, "lattices", len(lattices), "flags", tests,
          "mixed inertia", mixed, "proper with nonzero image", nonzero,
          "cyclotomic top", cyclo)


def jordan_transfer(g, step, q):
    # Translations form the abelian normal subgroup. A transversal is
    # given by the pure powers of the selected Jordan operator.
    a, i = g
    assert q % step == i % step == 0
    zero = (0,)*len(a)
    val = (zero, 0)
    for j in range(0, q, step):
        h = compose((zero, j), g, q)
        w = compose(h, inv((zero, h[1]), q), q)
        assert not w[1]
        val = compose(val, w, q)
    return val


def noncentral():
    rng = Random(730551)
    checked = 0
    for p in (3, 5, 7, 11):
        for b in range(2, min(7, p)):
            for t in (1, 2, 3):
                q = p**t
                for m in range(1, min(2, t)+1):
                    step = p**(t-m)
                    for _ in range(9):
                        g = tuple(rng.randrange(q) for _ in range(b)), step*rng.randrange(p**m)
                        assert jordan_transfer(g, step, q) == power(g, p**m, q)
                        checked += 1
        g = ((0,)*(p-1)+(1,), 0)
        assert jordan_transfer(g, 1, p) == ((1,)+(0,)*(p-1), 0)
        assert power(g, p, p) == ((0,)*p, 0)
    print("Jordan transfers", checked, "and four counterexamples at class p")


if __name__ == "__main__":
    flags(5, 1)
    flags(3, 2)
    flags(5, 2)
    noncentral()
