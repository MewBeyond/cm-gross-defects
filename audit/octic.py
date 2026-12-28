"""Integer certificates for the two primes of the octic example.

Only the standard library is used. Coefficients are in ascending order.
Two different tests count the transversals over the residue field.
"""

from itertools import combinations, product
from math import isqrt

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

F = [11, -31, 27, -9, 1]
G = [11, 0, 31, 0, 27, 0, 9, 0, 1]
# Root, exponent, generator of the power of the corresponding prime.
GENERATORS = {
    509: [
        (45, 2, [25, 0, 43, 8, 21, 6, 3, 1]),
        (123, 1, [-8, 7, -14, 14, -7, 7, -1, 1]),
        (140, 1, [4, 1, 13, 0, 7, 0, 1, 0]),
        (251, 2, [-15, 26, -23, 46, -9, 22, -1, 3]),
    ],
    1619: [
        (32, 2, [-15, 36, -37, 57, -20, 24, -3, 3]),
        (89, 1, [-2, 8, 0, 14, 0, 7, 0, 1]),
        (312, 2, [-28, 16, -44, 31, -21, 15, -3, 2]),
        (495, 2, [-25, -2, -53, 11, -28, 7, -4, 1]),
    ],
}
# Plus minor, minus matrix, determinant, normal form, discriminant, root count.
EXPECTED = {
    509: (153, [[298, 456, 412, 64], [323, 171, 213, 360],
                [157, 454, 17, 149], [271, 332, 158, 145]],
          506, [[437, 488], [101, 505]], 212, 0),
    1619: (1289, [[514, 59, 116, 586], [141, 1113, 658, 1547],
                  [506, 616, 317, 421], [1386, 491, 1469, 365]],
           901, [[1492, 319], [707, 242]], 514, 2),
}


EXTRA = {
    509: (
        [45173878313, 45126559715, 45700350851, 30552201999],
        [[191, 398, 483, 455], [426, 446, 63, 83], [372, 420, 461, 274]],
        [[127, 471], [168, 422]], [[292, 52], [88, 252]], [[264, 45], [389, 63]],
        [197, 204, 93, 249, 437, 159], 373, 450),
    1619: (
        [4328607912290, 2378022507241, 1097870116, 2286030700987],
        [[252, 16, 1387, 1583], [136, 1483, 1176, 443], [152, 116, 1140, 211]],
        [[443, 449], [779, 1567]], [[791, 1001], [58, 268]], [[410, 57], [961, 41]],
        [523, 615, 1046, 1347, 1025, 1443], 1154, 1040),
}
WITNESSES = {
    335: (1006, 225, 1288, [152, 67, 2, 1430], [701, 835, 393, 1051]),
    1284: (1548, 1509, 1045, [105, 493, 2, 1258], [1263, 1506, 1477, 1345]),
}


def value(f, t):
    z = 0
    for a in reversed(f):
        z = z * t + a
    return z


def derivative(f):
    return [i * a for i, a in enumerate(f)][1:]


def det(m):
    """Bareiss elimination over the integers, with exact division."""
    a = [row[:] for row in m]
    n = len(a)
    assert all(len(row) == n for row in a)
    if not n:
        return 1
    den, sign = 1, 1
    for j in range(n - 1):
        if not a[j][j]:
            i = next((i for i in range(j + 1, n) if a[i][j]), None)
            if i is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        for i in range(j + 1, n):
            for k in range(j + 1, n):
                v = a[i][k] * a[j][j] - a[i][j] * a[j][k]
                q, rem = divmod(v, den)
                assert not rem
                a[i][k] = q
        den = a[j][j]
    return sign * a[-1][-1]


def norm(f, g):
    """Determinant of multiplication by g in Z[T]/f, f monic."""
    n = len(f) - 1
    assert f[-1] == 1 and len(g) <= n
    row = g + [0] * (n - len(g))
    a = []
    for _ in range(n):
        a.append(row)
        row = [x - row[-1] * c for x, c in zip([0] + row[:-1], f)]
    return det(a)


def field():
    assert G == [0 if i % 2 else (-1)**(i//2) * F[i//2] for i in range(9)]
    assert [value(F, t) for t in (0, 1, 2, 3, 5)] == [11, -1, 1, -1, 31]
    # Over F2 the quartic has no root and the only monic irreducible
    # quadratic has nonzero remainder.
    assert value(F, 0) % 2 and value(F, 1) % 2
    rem = F[:]
    for i in range(4, 1, -1):
        for j in range(i - 2, i + 1):
            rem[j] = (rem[j] - rem[i]) % 2
    assert any(rem)
    # Reduction at three, using monic trial divisors and then Frobenius.
    trials = 0
    for n in range(1, 5):
        for c in product(range(3), repeat=n):
            h = G[:]
            for i in range(8, n-1, -1):
                for j in range(n):
                    h[i-n+j] = (h[i-n+j] - h[i]*c[j]) % 3
            assert any(h[:n])
            trials += 1
    assert trials == 120
    v = [1]+[0]*7
    for i in range(1, 82):
        v = [(a-v[-1]*b) % 3 for a, b in zip([0]+v[:-1], G[:-1], strict=True)]
        if i == 9:
            assert v == [0, 1, 0, 2, 0, 0, 0, 0]
    assert v == [0, 2, 0, 0, 0, 0, 0, 0]
    print("Monic trial divisors modulo three", trials, "fourth Frobenius is negation on roots")
    assert norm(F, derivative(F)) == 725
    assert F[0] == 11 and 725 % 11
    assert [norm(F, [c, -1]) for c in (1, 2, 3)] == [-1, 1, -1]


def first_split_primes():
    """Every local root of the monic defining polynomial is integral.
    Eight local roots imply complete linear factorization modulo p, possibly
    with repetition. Check this necessary condition in two different ways.
    """
    survivors = []
    count = 0
    for p in range(2, 1620):
        if any(p % j == 0 for j in range(2, isqrt(p)+1)):
            continue
        count += 1

        # Divide out each root with its full multiplicity, including at bad primes.
        h = G[:]
        roots = []
        for r in range(p):
            while len(h) > 1 and value(h, r) % p == 0:
                roots.append(r)
                for i in range(len(h)-1, 0, -1):
                    h[i-1] = (h[i-1] + r*h[i]) % p
                assert h[0] == 0
                h = h[1:]

        # Check G | (X^p-X)^8 by repeated squaring in the quotient ring.
        def mul_mod(a, b):
            product = [0]*15
            for i, v in enumerate(a):
                for j, u in enumerate(b):
                    product[i+j] += v*u
            for k in reversed(range(8, 15)):
                for j in range(8):
                    product[k-8+j] -= G[j]*product[k]
            return [x % p for x in product[:8]]

        y = [1]
        for bit in bin(p)[2:]:
            y = mul_mod(y, y)
            if bit == "1":
                y = mul_mod(y, [0, 1])
        y[1] = (y[1]-1) % p
        for _ in range(3):
            y = mul_mod(y, y)
        assert (len(h) == 1) == (not any(y))
        if not any(y):
            assert len(set(roots)) == 8
            assert all(value(derivative(G), r) % p for r in roots)
            survivors.append(p)
    assert survivors == [509, 1619]
    print("Primes tested for complete splitting", count, "survivors", survivors)


def lift(r, p, precision):
    assert value(G, r) % p == 0
    s = pow(value(derivative(G), r), -1, p)
    m = p
    for _ in range(precision - 1):
        r += (-(value(G, r) // m) * s % p) * m
        m *= p
        assert value(G, r) % m == 0
    return r


def logs(p, precision):
    """Compute (p-1)log_p(u)/p modulo p^precision, with log_p(p)=0."""
    q = p**precision
    assert p > precision + 2 and p % 2 == 1

    def log(u, v=0):
        assert u % (p**v) == 0
        u //= p**v
        assert u % p
        b = pow(u, p - 1, q*p) - 1
        assert b % p == 0
        # For j > precision, v_p(b^j/j) >= precision+1.
        return sum((-1)**(j+1) * (b**j // p) * pow(j, -1, q)
                   for j in range(1, precision+1)) % q

    data = GENERATORS[p]
    roots = [lift(r, p, precision+1+max(h for _, h, _ in data)) for r, _, _ in data]
    assert len({e*x % p for x in roots for e in (1, -1)}) == 8
    u = [[log(c + x*x) for x in roots] for c in (1, 2, 3)]
    assert all(sum(row) % q == 0 for row in u)
    a = []
    for i, (r, h, g) in enumerate(data):
        assert norm(G, g) == p**h and value(g, r) % p == 0
        pos = [log(value(g, t), h if i == j else 0) for j, t in enumerate(roots)]
        neg = [log(value(g, -t)) for t in roots]
        assert (sum(pos) + sum(neg)) % q == 0
        a.append([(x-y) * pow(h, -1, q) % q for x, y in zip(pos, neg)])
    return u, a


def mul(a, b, q):
    assert len(a[0]) == len(b)
    return [[sum(x*y for x, y in zip(row, col)) % q for col in zip(*b)] for row in a]


def ident(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inverse(a, q):
    n = len(a)
    s = pow(det(a), -1, q)
    b = [[s * (-1)**(i+j) * det([r[:i]+r[i+1:] for r in a[:j]+a[j+1:]]) % q
          for j in range(n)] for i in range(n)]
    assert mul(a, b, q) == ident(n)
    return b


def chart(a, q):
    pairs = [[r, t] for r, t in zip(ident(4), a)]
    for l, r in combinations(pairs, 2):
        assert pow(det(l+r), -1, q)
    w = inverse(pairs[0]+pairs[1], q)
    cdef = []
    for pair in pairs[2:]:
        t = mul(pair, w, q)
        cdef.extend([[r[:2] for r in t], [r[2:] for r in t]])
    c, d, e, f = cdef
    b = mul(c, inverse(e, q), q)
    t = mul(mul(b, f, q), inverse(d, q), q)
    assert mul(b, e, q) == c and mul(t, d, q) == mul(b, f, q)
    tr = t[0][0]+t[1][1]
    assert pow(det(t), -1, q) and pow(1-tr+det(t), -1, q)
    return t, (tr*tr-4*det(t)) % q


def plucker(a, p):
    """The four exterior equations, then the Klein quadric in their kernel."""
    edges = list(combinations(range(4), 2))
    m = [[(a[i][v] if u == i else -a[i][u] if v == i else 0) % p
          for u, v in edges] for i in range(4)]
    pivots = []
    for j in range(6):
        k = len(pivots)
        t = next((i for i in range(k, 4) if m[i][j]), None)
        if t is None:
            continue
        m[k], m[t] = m[t], m[k]
        m[k] = [v * pow(m[k][j], -1, p) % p for v in m[k]]
        for i in range(4):
            if i != k:
                m[i] = [(v-m[i][j]*w) % p for v, w in zip(m[i], m[k])]
        pivots.append(j)
    assert len(pivots) == 4
    rest = [i for i in range(6) if i not in pivots]
    count = 0
    for s in range(p+1):
        b = [0]*6
        b[rest[0]], b[rest[1]] = (0, 1) if s == p else (1, s)
        for j, row in zip(pivots, m):
            b[j] = -sum(v*w for v, w in zip(row, b)) % p
        if (b[0]*b[5] - b[1]*b[4] + b[2]*b[3]) % p == 0:
            count += 1
    return count


def details(p, units, a, t):
    lifts, u, c, d, j, minors, dt, di = EXTRA[p]
    assert lifts == [lift(r, p, 4) for r, _, _ in GENERATORS[p]]
    assert units == u
    pairs = [[r, s] for r, s in zip(ident(4), a)]
    assert [det(l+r) % p for l, r in combinations(pairs, 2)] == minors

    def add(b, e):
        return [[(i+j) % p for i, j in zip(r, s)] for r, s in zip(b, e)]

    first = mul(c, pairs[0], p)
    second = mul(d, pairs[1], p)
    assert add(first, second) == pairs[2]
    assert add(first, mul(t, second, p)) == mul(j, pairs[3], p)
    assert det(t) % p == dt and (1-t[0][0]-t[1][1]+dt) % p == di


def witnesses(a, p, precision):
    """Lift both marked directions and check each local proportionality at p^precision."""
    q = p**precision
    t, disc = chart(a, q)
    (aa, b), (cc, dd) = t
    pairs = [[r, s] for r, s in zip(ident(4), a)]
    w = inverse(pairs[0]+pairs[1], q)
    cd = mul(pairs[2], w, q)
    c, d = [r[:2] for r in cd], [r[2:] for r in cd]
    frames, actions, data = [], [], []
    for w0, expected in WITNESSES.items():
        v = w0
        for i in range(1, precision):
            m = p**i
            v += ((disc-v*v)//m * pow(2*v, -1, p) % p)*m
            assert (v*v-disc) % (p*m) == 0
        z = (v-aa+dd)*pow(2*b, -1, q) % q
        lam = (aa+b*z) % q
        assert (lam*z-cc-dd*z) % q == 0 and (lam+1) % p and (lam-1) % p
        u = [[1], [z]]
        assert mul(t, u, q) == [[lam], [lam*z % q]]
        av, bv = mul(inverse(c, q), u, q), mul(inverse(d, q), u, q)
        x, y = mul(w, av+bv, q), mul(w, av+[[0], [0]], q)
        assert all(r[0] % p for r in x)
        assert any((x[i][0]*y[j][0]-x[j][0]*y[i][0]) % p
                   for i, j in combinations(range(4), 2))
        for pair in pairs:
            assert det(mul(pair, [[r[0], s[0]] for r, s in zip(x, y)], q)) % q == 0
        rx = mul(a, x, q)
        assert (z % p, lam % p, -pow(lam, -1, p) % p, [r[0] % p for r in x],
                [r[0] % p for r in rx]) == expected
        block = [[r[0], s[0]] for r, s in zip(x, y)]
        graph = mul(block, inverse(block[:2], q), q)
        slopes = [u[0]*pow(v[0], -1, q) % q for u, v in zip(rx, x)]
        action = [[e*v % q for v in row] for e, row in zip(slopes, graph)]
        assert graph[:2] == ident(2) and mul(a, graph, q) == action
        assert all(det([r, s]) % p != 0 for r, s in combinations(graph, 2))
        # The four coordinate kernels really give four different punctures.
        for i, (r, s) in enumerate(graph):
            point = mul(graph, [[-s], [r]], q)
            image = mul(a, point, q)
            assert point[i] == image[i] == [0]
            assert all(point[j][0] % p for j in range(4) if j != i)
            wedge = [[point[j][0]*a[j][h] - image[j][0]*(h == j)
                      for h in range(4)] for j in range(4)]
            span = wedge + pairs[i]

            def nonzero_minor(rows, size):
                return any(det([[row[col] for col in cols] for row in subset]) % p
                           for subset in combinations(rows, size)
                           for cols in combinations(range(4), size))

            assert nonzero_minor(wedge, 2) and not nonzero_minor(wedge, 3)
            assert nonzero_minor(span, 3) and not nonzero_minor(span, 4)
            assert mul(wedge, graph, q) == [[0, 0] for _ in range(4)]
            assert mul(span, point, q) == [[0] for _ in span]
        frames.append(graph)
        actions.append(action)
        data.append([w0, [v % p for v in slopes], [[v % p for v in row] for row in graph[2:]]])
        if precision == 5:
            print(f"  w={w0}  slope={z%p}  eigenvalue={lam%p}  t=1 residues={expected[3]}")
    P = [l+r for l, r in zip(*frames)]
    Y = [l+r for l, r in zip(*actions)]
    assert mul(Y, inverse(P, q), q) == a
    assert all((v-w) % p for v, w in zip(data[0][1], data[1][1]))
    if precision == 5:
        print("  Scaled slopes and normalized planes", data)
    return data


def main():
    field()
    first_split_primes()
    for p in sorted(GENERATORS):
        assert p > 2 and all(p % i for i in range(2, isqrt(p)+1))
        u, a = logs(p, 1)
        s = det([r[:3] for r in u]) % p
        t, delta = chart(a, p)
        roots = [x for x in range(p) if x*x % p == delta]
        count = plucker(a, p)
        assert len(roots) == count and 0 not in roots
        assert (s, a, det(a) % p, t, delta, count) == EXPECTED[p]
        assert s and det(a) % p
        details(p, u, a, t)
        if count:
            assert roots == [335, 1284]
            witnesses(a, p, 1)
        else:
            assert pow(212, 254, 509) == 508
        u5, a5 = logs(p, 5)
        t5, d5 = chart(a5, p**5)
        for lo, hi in [(u, u5), (a, a5), (t, t5)]:
            assert lo == [[v % p for v in r] for r in hi]
        assert d5 % p == delta
        print(f"p={p}  unit minor={s}  det(R)={det(a)%p}  discriminant={delta}"
              f"  roots={roots}  transversals={count}")
        print(f"  R={a}  T={t}")
        if count:
            witnesses(a5, p, 5)


if __name__ == "__main__":
    main()
