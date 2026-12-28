"""Curves over parameter lines. The default instance uses conductor 29 at 233.

Everything is over the prime field. The polynomial arrays are in ascending order.
No algebra packages or stored algebraic-number approximations are used.
"""
from itertools import combinations, combinations_with_replacement
from collections import Counter

import descent as D
from etale import Quotient

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

p = 233
Z = (0, 1, 2, 3, 4, 7)
a = [1, 1, 1, 2, 2]
pairs = list(combinations(range(5), 2))


def plus(A, B, s=1):
    C = [0]*max(len(A), len(B))
    for i, x in enumerate(A):
        C[i] = x
    for i, x in enumerate(B):
        C[i] = (C[i]+s*x) % p
    return C


def times(A, B):
    if not A or not B:
        return []
    C = [0]*(len(A)+len(B)-1)
    for i, x in enumerate(A):
        if x:
            for j, y in enumerate(B):
                C[i+j] += x*y
    return [z % p for z in C]


def at(A, t):
    if t is None:
        return A[-1]
    x = 0
    for y in reversed(A):
        x = (x*t+y) % p
    return x


def trim(v):
    l = len(v)
    while l and not v[l-1]:
        l -= 1
    return v[:l]


def divmodp(A, B):
    A, B = trim(A), trim(B)
    q = [0]*max(0, len(A)-len(B)+1)
    u = pow(B[-1], -1, p)
    while len(A) >= len(B):
        j = len(A)-len(B)
        q[j] = A[-1]*u % p
        for i, x in enumerate(B):
            A[i+j] = (A[i+j]-x*q[j]) % p
        A = trim(A)
    return q, A


def gcd(A, B):
    A, B = trim(A), trim(B)
    while B:
        A, B = B, divmodp(A, B)[1]
    return [x*pow(A[-1], -1, p) % p for x in A]


def deriv(A):
    return [i*x % p for i, x in enumerate(A)][1:]


def syz(M, degs):
    """Find polynomial column relations with given homogeneous degrees."""
    n = len(M[0][0])+degs[0]
    rows = []
    for row in M:
        assert all(len(y)+k == n for y, k in zip(row, degs, strict=True))
        for j in range(n):
            rows.append([y[j-l] if 0 <= j-l < len(y) else 0
                         for y, k in zip(row, degs) for l in range(k+1)])
    out = []
    for v in D.kernel(rows):
        C, start = [], 0
        for k in degs:
            C.append(v[start:start+k+1])
            start += k+1
        for row in M:
            assert not any(sumprod(row, C))
        out.append(C)
    return out


def sumprod(row, col):
    L = []
    for x, y in zip(row, col, strict=True):
        L = plus(L, times(x, y))
    return L


def det(A):
    B = D.rem(A)
    z = 1
    for i in range(len(B)):
        j = next((k for k in range(i, len(B)) if B[k][i]), None)
        if j is None:
            return 0
        if i != j:
            B[i], B[j] = B[j], B[i]
            z = -z
        z = z*B[i][i] % p
        s = pow(B[i][i], -1, p)
        for j in range(i+1, len(B)):
            if B[j][i]:
                t = B[j][i]*s % p
                for k in range(i, len(B)):
                    B[j][k] = (B[j][k]-t*B[i][k]) % p
    return z


def interpolate(xs):
    # Forward differences at 0,1,... .
    f, g, v = [], [1], list(xs)
    for i in range(len(xs)):
        f = plus(f, g, v[0])
        v = [(y-x) % p for x, y in zip(v, v[1:])]
        if len(v):
            g = times(g, [-i, 1])
            g = [x*pow(i+1, -1, p) % p for x in g]
    return f


def onto(M, bound):
    """Show full row rank everywhere, by a gcd of maximal minors."""
    n = len(M)
    atinf = [[f[-1] for f in row] for row in M]
    assert len(D.rowreduce(atinf)[1]) == n
    N = []
    for t in range(bound+1):
        N.append([[at(f, t) for f in row] for row in M])
    g = []
    for I in combinations(range(len(M[0])), n):
        if not det([[row[j] for j in I] for row in N[0]]):
            continue
        f = interpolate([det([[row[j] for j in I] for row in A]) for A in N])
        g = gcd(g, f)
        if len(g) == 1:
            return
    raise ValueError("rank not certified")


def pencil(R, parameter=D.parametrization):
    S, (u, v) = parameter(R, Z)
    y, z = D.mv(R, u), D.mv(R, v)
    M = [[[((v[i]*r-z[i]*e) % p), (u[i]*r-y[i]*e) % p]
          for r, e in zip(R[i], D.eye(D.d)[i])] for i in S]
    onto(M, 8)
    x = list(map(list, zip(v, u)))
    cols = [x]
    for m, n in [(1, 4), (2, 10)]:
        sol = syz(M, [m]*14)
        assert len(sol) == n
        def vectors():
            return [[j for f in col for j in [0]*b+f+[0]*(m+1-b-len(f))]
                    for col in cols for b in range(m+2-len(col[0]))]
        for f in sol:
            A = vectors()
            if len(D.rowreduce(A+[sum(f, [])])[1]) > len(A):
                cols.append(f)
        assert len(vectors()) == n
    assert [len(c[0])-1 for c in cols] == [1]+a
    onto(cols, 8)
    # Forms on successive quotient coordinates.
    E = cols[1:]
    F = [[sumprod([[x] for x in row], col) for row in R] for col in E]
    L = [[plus(times(E[i][k], F[j][k]), times(E[j][k], F[i][k]), -1)
          for i, j in pairs] for k in Z]
    onto(L, 24)
    degs = [7-a[i]-a[j] for i, j in pairs]
    N = syz(L, degs)
    assert len(N) == 4
    onto(N, 20)
    return N


def charts(N, t):
    V = [[at(f, t) for f in row] for row in N]
    Q = D.wedge(V)
    m2, m3 = [list(combinations_with_replacement(range(4), k)) for k in (2, 3)]
    labels = [[m3.index(tuple(sorted((i,)+m))) for m in m2] for i in range(4)]
    rows = []
    for i in range(4):
        for q0 in Q:
            v = [0]*20
            for j, x in zip(labels[i], q0):
                v[j] = x
            rows.append(v)
    return Q, rows, labels


def choose(data, reverse=False):
    Q, rows, labels = data
    r = D.rowreduce(D.tr(rows[::-1] if reverse else rows))[1]
    cols = D.rowreduce([v[::-1] for v in Q] if reverse else Q)[1]
    if reverse:
        r = sorted(19-j for j in r)
        cols = [9-j for j in cols]
    assert len(r) == 15 and len(cols) == 5
    return r, [j for j in range(10) if j not in cols]


def switches(data, r, f, i, j):
    # det of 15 ideal cubics plus five multiples of Z*l_i-l_j.
    _, rows, labels = data
    base = [rows[k] for k in r]
    A = D.eye(20)
    u = [A[labels[i][k]] for k in f]
    v = [A[labels[j][k]] for k in f]
    samples = [det(base+[[(z*x-y) % p for x, y in zip(a, b)]
                          for a, b in zip(u, v)]) for z in range(6)]
    return interpolate(samples)


def sylvester():
    """Return the integer monomial expansion of the quintic discriminant."""
    state = {0: Counter({(): 1})}
    for i in range(9):
        new = {}
        for used, co in state.items():
            for a0 in range(0 if i < 4 else 1, 6):
                j = i+a0 if i < 4 else i-5+a0
                if (used >> j) & 1:
                    continue
                target = new.setdefault(used | (1 << j), Counter())
                factor = (1 if i < 4 else a0)*(-1)**((used >> j).bit_count())
                for m, v in co.items():
                    target[tuple(sorted(m+(a0,)))] += v*factor
        state = new
    terms = {}
    for key, v in state[511].items():
        if v:
            assert key[-1] == 5
            terms[key[:-1]] = v
    return terms


def discriminant(F):
    table = {(): [1]}

    def mult(m):
        if m not in table:
            table[m] = times(mult(m[:-1]), F[m[-1]])
        return table[m]
    out = []
    for m, z in sylvester().items():
        out = plus(out, mult(m), z)
    return trim(out)


def packed(A, B):
    """Pack coefficients in 32- or 64-bit limbs. No carries between terms."""
    if not A or not B:
        return []
    from struct import pack, unpack
    k = len(A)+len(B)-1
    size = min(len(A), len(B))*(p-1)**2
    width, unit = (4, "I") if size < 2**32 else (8, "Q")
    assert size < 2**(8*width)

    def asint(x):
        return int.from_bytes(pack("<%d%s" % (len(x), unit), *x), "little")
    raw = (asint(A)*asint(B)).to_bytes(k*width, "little")
    return [v % p for v in unpack("<%d%s" % (k, unit), raw)]


class Residue(Quotient):
    def __init__(self, h):
        super().__init__(p, h)
        rev = h[::-1]
        self.inv = [1]
        for i in range(1, len(h)):
            self.inv.append(-sum(x*y for x, y in zip(self.inv, rev[i:0:-1])) % p)
        assert not any(packed(rev, self.inv)[1:len(h)-1])

    def mul(self, x, y):
        z = packed(x, y)
        k = len(z)-len(self.f)+1
        if k > 0:
            q = packed(z[::-1][:k], self.inv[:k])[:k][::-1]
            z = self.sub(z, packed(q, self.f))
        assert len(z) < len(self.f)
        return trim(z)


def component_degrees(disc):
    A = Residue(disc)
    t = [0, 1]
    remaining = disc
    pieces = {}
    for j in range(1, 118):
        t = A.power(t, p)
        g = gcd(remaining, A.sub(t, [0, 1]))
        if len(g) == 1:
            continue
        assert len(g)-1 == j
        pieces[j] = g
        remaining, r = divmodp(remaining, g)
        assert not r
    assert remaining == [1]
    return pieces


def residue_cubic(h, F):
    K = Residue(h)

    def normalize(A):
        while A and not A[-1]:
            A.pop()
        return A

    def monic(A):
        c = K.invert(A[-1])
        return [K.mul(c, x) for x in A]

    def divide(f, g):
        f = f[:]
        assert g[-1] == [1]
        q = [[] for _ in range(max(0, len(f)-len(g)+1))]
        while len(f) >= len(g):
            i = len(f)-len(g)
            t = q[i] = f[-1]
            for j, x in enumerate(g):
                f[i+j] = K.sub(f[i+j], K.mul(t, x))
            normalize(f)
        return q, f

    def common(f, g):
        while g:
            g = monic(g)
            f, g = g, divide(f, g)[1]
        return monic(f)

    f = monic([divmodp(x, h)[1] for x in F])
    g = common(f, [K.mul([i], x) for i, x in enumerate(f) if i])
    assert len(g) == 2
    a, r = divide(f, g)
    assert not r
    c, r = divide(a, g)
    assert not r and len(c) == 4 and divide(c, g)[1]
    assert common(c, [K.mul([i], x) for i, x in enumerate(c) if i]) == [[1]]

    def product(u, v):
        z = [[] for _ in range(len(u)+len(v)-1)]
        for i, x in enumerate(u):
            for j, y in enumerate(v):
                z[i+j] = K.sub(z[i+j], K.neg(K.mul(x, y)))
        return divide(z, c)[1]

    t = [[1]]
    x = [[], [1]]
    for bit in bin(p**(len(h)-1))[2:]:
        t = product(t, t)
        if bit == '1':
            t = product(t, x)
    t += [[]]*(2-len(t))
    t[1] = K.sub(t[1], [1])
    r = len(common(c, normalize(t)))-1
    return {0: (3,), 1: (1, 2), 3: (1, 1, 1)}[r]


def projections(N):
    test = [charts(N, t) for t in range(133)]
    lead, disc, polynomials = [], [], []
    for t, i, j in [(0, 0, 1), (1, 1, 2)]:
        r, f = choose(test[t], t)
        assert r == [list(range(14))+[15], [4]+list(range(6, 20))][t]
        assert f == [list(range(5, 10)), list(range(5))][t]
        vals = [switches(data, r, f, i, j) for data in test]
        bound = sum(7+a[4-k % 5] for k in r)
        assert bound == [127, 125][t]
        F = [interpolate(v[:bound+1]) for v in zip(*vals)]
        assert all([at(h, k) for h in F] == vals[k] for k in range(bound+1, len(vals)))
        assert [h[-1] for h in F] == switches(charts(N, None), r, f, i, j)
        assert F[-1][-1]
        lead = gcd(lead, F[-1])
        delta = discriminant(F)
        assert len(delta)-1 == bound*8
        disc = gcd(disc, delta)
        polynomials.append((F, delta))
    assert lead == [1] and len(disc) == 169 and gcd(disc, deriv(disc)) == [1]
    for F, delta in polynomials:
        # The common factor is simple and leading coefficients are
        # units there. The common roots are true branch points.
        assert gcd(disc, deriv(delta)) == [1]
        assert gcd(disc, F[-1]) == [1]
        print("Discriminant", len(delta)-1, "test", delta[0], delta[-1])
    print("common simple branch polynomial", len(disc)-1, disc[:5], disc[-5:])
    return disc, [F for F, _ in polynomials]


def check(N):
    disc, polynomials = projections(N)
    assert all(at(disc, j) for j in range(p))
    pieces = component_degrees(disc)
    wanted = {11: (1, 2), 13: (3,), 27: (1, 2), 117: (1, 1, 1)}
    for F in polynomials:
        degrees = {k: residue_cubic(h, F) for k, h in pieces.items()}
        assert degrees == wanted
    print("Frobenius on the three simple points", sorted(wanted.items()))
    return disc


if __name__ == "__main__":
    D.field(29)
    N = pencil(D.regulator())
    check(N)
