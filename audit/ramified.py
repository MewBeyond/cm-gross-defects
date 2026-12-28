"""Ramification, unit ranks and the two-block formula.

Arithmetic checks use power bases and integer polynomials. The second
logarithm check uses a rational series independently of the limit formula.
"""
from fractions import Fraction
from itertools import combinations, product
from random import Random

import equivalent
from geometry import dot, proj, rank
from octic import det, derivative, norm, value
from places import spans
from which import blocks

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

F = [2, -2, -16, 4, 14, -4, -3, 1]
G = [-2, -6, 4, 15, -2, -8, 0, 1]
A = [0, -4, -5, 4, 2, -1, 0]
B = [-1, 2, -6, -7, 5, 2, -1]
C = [-2, 4, 13, 2, -7, -1, 1]
UNITS = [
    [[-1, -1, 1], [-1, -2, 1, 1], [-1, 1, -1, -1, 1],
     [1, -2, -1, 1], [-1, -2, -2, 1, 1], [1, 2, 0, 1, -2, -2, 1]],
    [[-1, -1, 1], [-1, 1, 1], [-1, -2, 1, 1],
     [-1, -2, 2], [-1, -1, 2, 1], [-1, -2, 2, 0, 2, 2]]
]


def mul(f, u, v, modulus=None):
    d = len(f)-1
    z = [0]*(2*d-1)
    for j, a in enumerate(u):
        for k, b in enumerate(v):
            z[j+k] += a*b
    for i in reversed(range(d, len(z))):
        for j, a in enumerate(f[:-1]):
            z[i-d+j] -= a*z[i]
    return z[:d] if modulus is None else [a % modulus for a in z[:d]]


def power(f, u, n, modulus):
    z = [1]+[0]*(len(f)-2)
    while n:
        if n & 1:
            z = mul(f, u, z, modulus)
        u = mul(f, u, u, modulus)
        n //= 2
    return z


def linear_factors(f, p, roots):
    z = [1]
    for a in roots:
        z = [(x-a*y) % p for x, y in zip([0]+z, z+[0])]
    assert [x % p for x in f] == z


def log_minor(f, units, p, m, t):
    """Compare (u^(m*p^t)-1)/p^t with log(u^(m*p^start))/p^start."""
    start = 2 if p == 2 else 1
    bits = t-1 if p == 2 else t
    M = p**bits
    d = len(f)-1
    rows = []
    for u in units:
        assert abs(norm(f, u)) == 1
        high = power(f, u, m*p**t, M*p**t)
        high[0] -= 1
        assert all(x % p**t == 0 for x in high)
        q = [x//p**t % M for x in high]
        base = power(f, u, m*p**start, M*p**start)
        base[0] -= 1
        assert all(x % p**start == 0 for x in base)
        base = [x//p**start for x in base]
        # Larger terms vanish since ord_p(j) <= log_2(j).
        z = [1]+[0]*(d-1)
        total = [Fraction(0)]*d
        for j in range(1, 2*bits+4):
            z = mul(f, z, base, M)
            coef = Fraction((-p**start)**(j-1), j)
            total = [a+b*coef for a, b in zip(total, z)]
        assert q == [x.numerator*pow(x.denominator, -1, M) % M for x in total]
        rows.append(q[1:])
    return det(rows) % M


def cubic():
    # Divide G(Y) by Y^3 - A Y^2 + B Y - C over Z[T]/F.
    r = [[a]+[0]*6 for a in G]
    for i in range(7, 2, -1):
        for j, c in enumerate((C, [-a for a in B], A)):
            add = mul(F, r[i], c)
            r[i-3+j] = [a+b for a, b in zip(r[i-3+j], add)]
    assert r[:3] == [[0]*7]*3
    # All 3-element subsets yield nonsingular circulant matrices.
    vals = set()
    for S in combinations(range(7), 3):
        vals.add(abs(det([[int((i-j) % 7 in S) for i in range(7)] for j in range(7)])))
    return sorted(vals)


def certificates():
    p = 59
    f = equivalent.F
    linear_factors(f, p, [57, 47, 47, 47])
    assert value(f, 47) % p**2 != 0
    for t, answers in [(57, (-1, 1)), (47, (1, -1))]:
        assert tuple(pow(x, 29, p) for x in (-t, -value(equivalent.B, t))) == tuple(a % p for a in answers)
    residues = [log_minor(f, equivalent.UNITS, p, 58, t) for t in (2, 4)]
    assert residues == [46*59, 7096992]
    print("At 59 signs (-,+), (+,-) and two unit minors", residues)
    for i, poly in enumerate((F, G)):
        signs = ([-8, -6, -4, 0, 3, 7, 9, 12], [-9, -8, -4, -2, 0, 4, 6, 12])[i]
        assert all((-1)**(j+1)*value(poly, Fraction(a, 4)) > 0 for j, a in enumerate(signs))
        assert all(value(poly, a) % 3 for a in range(3))
        assert power(poly, [0, 1], 3**7, 3) == [0, 1]+[0]*5
        assert -norm(poly, derivative(poly)) == 670188544 == 2**10*809**2
        assert all(809 % q for q in range(2, 29))
        f809 = ([163, 207, 294, 402, 402, 478, 478],
                [20, 635, 669, 317, 317, 639, 639])[i]
        linear_factors(poly, 809, [-a for a in f809])
        n = (6, 3)[i]
        linear_factors(poly, 2, [0]*n+[1]*(7-n))
        assert value(poly, 0) % 4 == 2
        if i:
            assert value(poly, 1) % 4 == 2
        residues = [log_minor(poly, UNITS[i], 2, 4, t) for t in (16, 20)]
        assert residues == [2**14, 376832]
        print("Real septic", i+1, "degree pattern", sorted([n, 7-n]), "dyadic unit minors", residues)
    determinants = cubic()
    assert determinants == [3, 24]
    print("Cubic identity and 35 incidence tests, absolute determinants", determinants)
    assert 10 not in [3*a+2 for a in (2, 3)]


def two_blocks():
    """Compare spans and wedges directly with the subspaces supported on one block."""
    rng = Random(7096992)
    tested = positive = boundary = 0
    for p in (2, 3):
        for d in range(2, 8):
            for j in range(1, d):
                for signs in product((-1, 1), repeat=2):
                    shape = sorted([j*signs[0], (d-j)*signs[1]], reverse=True)
                    g = sum(a > 0 for a in shape)
                    R = [tuple(rng.randrange(1, p) for _ in range(d)) for _ in range(g)]
                    L, _ = blocks(shape, R)
                    b = [len(M)-g for M in L]
                    assert [d-rank(M, d, p) for M in L] == b[::-1]
                    cut = abs(shape[0])
                    npos = 0
                    for x in proj(d, p):
                        y = [x[:cut]+(0,)*(d-cut), (0,)*cut+x[cut:]]
                        in_blocks = [any(u) and all(not dot(u, r, p) for r in L[1-i])
                                     for i, u in enumerate(y)]
                        eq = [spans(M, x, p) for M in L]
                        fibre = d-rank(eq[0]+eq[1], d, p)
                        rows = [r for M, A in zip(L, eq) if any(dot(a, x, p) for a in M) for r in A]
                        wedge = d-rank(rows, d, p)
                        assert fibre == 1+int(all(in_blocks))
                        if any(in_blocks) and any(not any(u) for u in y):
                            assert wedge == 1+b[1-in_blocks.index(True)]
                            boundary += 1
                        else:
                            assert wedge == fibre
                        npos += fibre == 2
                        tested += 1
                    assert npos == (p**b[0]-1)*(p**b[1]-1)//(p-1)
                    positive += npos
    print("Two blocks", tested, "directions", positive, "positive", boundary, "boundary")


def affine(p, poly, a):
    """Work with all points, directions and cosets over a small prime power."""
    b = len(poly)-1
    N, q, t = p**b, p**a, b//a
    assert t >= 2 and t*a == b
    points = list(range(N))
    rep = [[i//p**j % p for j in range(b)] for i in points]

    def encoding(u):
        return sum(x*p**i for i, x in enumerate(u))

    add = [[encoding([(x+y) % p for x, y in zip(u, v)]) for v in rep] for u in rep]
    times = [[encoding(mul(poly, u, v, p)) for v in rep] for u in rep]
    assert all(sorted(r) == points for r in times[1:])

    def exp(x, n):
        v = 1
        for _ in range(n):
            v = times[v][x]
        return v

    def trace(x):
        v = 0
        for _ in range(t):
            v = add[v][x]
            x = exp(x, q)
        return v

    tr = [trace(x) for x in points]
    assert len(set(tr)) == q
    normal = [tuple(tr[times[c][x]] for x in points) for c in points[1:]]
    dirs = {frozenset(x for x in points if not r[x]) for r in normal}
    planes = {frozenset(x for x in points if r[x] == v) for r in normal for v in set(tr)}
    R = (N-1)//(q-1)
    assert (len(dirs), len(planes)) == (R, q*R)
    assert all(len(U) == N//q for U in planes)
    assert all(sum(x in U for U in planes) == R for x in points)
    assert all(sum({x, y} <= U for U in planes) == (N//q-1)//(q-1)
               for x, y in combinations(points, 2))
    squares = {times[x][x] for x in points[1:]}
    actions = set()
    characters = set(product(range(2 if p % 2 else 1), range(1 if b % 2 else 2)))-{(0, 0)}
    feasible = {N: characters.copy(), R: characters.copy()}
    for j in range(b):
        frob = [exp(x, p**j) for x in points]
        for c in points[1:]:
            linear = [times[c][x] for x in frob]
            dc = {frozenset(linear[x] for x in U) for U in dirs}
            assert dc == dirs
            yf = sum(all(linear[x] in U for x in U) for U in dirs)
            for v in points:
                perm = tuple(add[x][v] for x in linear)
                actions.add(perm)
                zf = sum(x == y for x, y in enumerate(perm))
                xf = sum(all(perm[x] in U for x in U) for U in planes)
                assert 1+xf == yf+zf
                for h, k in characters:
                    if (h*(c not in squares)+k*j) % 2:
                        if zf != 1:
                            feasible[N].discard((h, k))
                        if yf != 1:
                            feasible[R].discard((h, k))
    assert len(actions) == N*(N-1)*b
    assert bool(feasible[N]) == (p != 2)
    assert bool(feasible[R]) == (p == 2 and (t & (t-1)) == 0)
    if feasible[N]:
        assert (1, 0) in feasible[N]
    if feasible[R]:
        assert (0, 1) in feasible[R]
    return len(actions)


def shapes():
    from math import gcd
    from classbound import primes
    total = sum(affine(p, f, a) for p, f, a in [
        (2, [1, 1, 1], 1), (2, [1, 1, 0, 1], 1), (2, [1, 1, 0, 0, 1], 1),
        (2, [1, 1, 0, 0, 1], 2), (3, [1, 0, 1], 1), (3, [-1, -1, 0, 1], 1),
        (5, [2, 0, 1], 1)])
    count = smaller = 0
    for p in primes(61):
        for a in range(1, 7):
            for t in range(2, 13):
                R = (p**(a*t)-1)//(p**a-1)
                cond = all(gcd(R, p**j-1) == 1 for j in range(1, 2*a*t, 2))
                assert cond == (p == 2 and not t & (t-1))
                count += 1
        for n in range(3, 80, 2):
            r = n
            while r % p == 0:
                r //= p
            good = True
            for ell in primes(81):
                if r % ell == 0:
                    order = next(j for j in range(1, ell) if pow(p, j, ell) == 1)
                    good &= not order % 2
            # Test the full affine action against the order condition.
            degree = next(j for j in range(2, 2*r+1, 2) if (p**j-1) % r == 0)
            criterion = all(sum((pow(p, j, r)*x+c-x) % r == 0 for x in range(r)) == 1
                            for j in range(1, degree, 2) for c in range(r))
            assert criterion == good
            smaller += 1
    print("Affine elements", total, "wild sizes", count, "order and fixed point tests", smaller)

if __name__ == "__main__":
    certificates()
    two_blocks()
    shapes()
