"""Depth formulas at the seven split primes, and independent finite checks.

Compare the 18 local subgroups directly with a three by two matrix
constructed by inverting the Schur coordinate map digit by digit.
"""
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import comb, factorial
from random import Random
import json

from classbound import interval, primes
from degree18 import A, F, HERE, PRIMES, TYPES, lift, norm
from detection import coin
from digits import local_matrix
from etale import Quotient, gcd, trim
from layers import factors
from octic import ident, mul, value

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def order(q):
    return next(i for i in range(1, 10) if pow(q, i, 19) in (1, 18))


def bounds():
    assert 122 < Q(factorial(9)*19**4, 9**9) < 123
    assert [p for p in primes(122) if p == 19 or p**order(p) <= 122] == [19, 37, 113]
    assert [norm(g) for g in ([2, -1], A, [-3, -1, 1])] == [19, 37, 113]
    D = 19**8 * 4**9 * 37
    pi = Q(314, 100)
    assert 4*D < 54**2*(2*pi)**18
    assert D < 12**12*pi**9
    assert [order(q) for q in primes(13)] == [9, 9, 9, 3, 3, 9]
    assert sum(interval(i)[1] for i in range(1, 65)) + 3 < Q(33, 5)
    z = Q(33, 5)**9
    for q in primes(13):
        f = order(q)
        lo, hi = interval(q)
        z *= (1-lo)**9/(1-hi**f)**(9//f)
    assert Q(190846, 1000) < z < Q(190847, 1000) < 191
    assert 54*12*191 == 123768 < min(PRIMES)
    print("Real norms 19, 37, 113 and upper class bound 123768")


def number(p, k, b):
    d = k*k
    return comb(d, b)*sum((-1)**j * comb(d-b, j) * ((p**(k-b-j)-1)//(p-1))
                          for j in range(k-b))


def extra(p, q, d):
    assert 0 <= d <= q
    if d:
        return Q(1, p**(2*q+d))*((1-Q(1, p**3))*sum(Q(1, p**(4*i)) for i in range(q-d))
                                 + Q(1, p**(4*(q-d))))
    if not q:
        return Q(1)
    rank1 = Q((p**3-1)*(p**2-1), p**6*(p-1))
    return extra(p, q-1, 0)/p**6 + rank1*Q(1, p**(2*q-2))


def count(p, l, k, eta, r, m, n):
    h = k-1
    assert n == m or k == 3
    total = Q(0)
    for b in range(k):
        points = number(p, k, b)
        for e in product(range(1, r-m+1), repeat=b):
            u = max(e, default=0)
            weight = Q(points*(p-1)**b, p**(2*sum(e)+eta*u))
            if n == m:
                total += weight
                continue
            v = min(e+(0,)*(h-b))
            for a in range(max(m+u, n+v), r+1):
                prob = Q(1, p**(eta*(a-m-u)))
                if a < r:
                    prob *= (1-Q(1, p**eta))
                total += weight*prob*extra(p, n-m, max(0, n-a+u))
    total *= l*p**(h*(r-1)+(k*h+eta)*(r-m))
    assert total.denominator == 1
    return total.numerator


def formulas():
    samples = []
    cases = 0
    for p in PRIMES:
        assert [number(p, 3, b) for b in range(3)] == [p*p-8*p+28, 9*(p-7), 36]
        l = TYPES[p].count(1)
        samples.append(count(p, l, 3, 1, 1, 1, 1))
        for eta in (0, 1):
            for r in range(1, 8):
                table = Counter()
                for m in range(1, r+1):
                    for n in range(m, r+1):
                        table[m, n] = count(p, l, 3, eta, r, m, n)
                        cases += 1
                assert table[r, r] == samples[-1]*p**(2*(r-1))
                # Recover exact orders by two-dimensional differences.
                def at(m, n):
                    return table[m, max(n, m)]
                exact = {(m, n): at(m, n)-at(m+1, n)-at(m, n+1)+at(m+1, n+1)
                         for m, n in table}
                assert min(exact.values()) >= 0 and sum(exact.values()) == table[1, 1]
                assert table[1, 1] < ((p**(9+eta)-1)//(p-1))*p**((8+eta)*(r-1))
    assert samples == [112988318474, 0, 102103894381, 125346445861,
                       196553015661, 219453834693, 690034092111]
    s = (HERE.parent/"paper"/"deep.tex").read_text(encoding="utf8")
    assert all(str(x) in s for x in samples if x)
    p = 101
    for r in range(1, 15):
        for m in range(1, r+1):
            a = (p-3)*p**(3*(r-m))
            b = 4*(p-1)*sum(p**(3*j) for j in range(r-m))
            assert count(p, 2, 2, 1, r, m, m) == 2*p**(r-1)*(a+b)
    print("Two full factors at level one", *samples)
    print("Joint extension counts", cases, "comparisons with the octic formula", 105)


def small():
    pairs = checks = 0
    for p, q in ((2, 1), (3, 1), (5, 1), (2, 2), (3, 2), (2, 3)):
        m = p**q
        columns = list(product(range(m), repeat=3))
        rows = {a: [set(tuple(t*x % m for x in a) for t in range(0, m, p**d))
                    for d in range(q+1)] for a in columns}
        # Either coordinate can be a unit when d=0.
        actual = [sum(b in rows[a][0] or a in rows[b][0]
                      for a in columns for b in columns)]
        for d in range(1, q+1):
            actual.append(sum(b in rows[a][d] for a in columns for b in columns))
        pairs += len(columns)**2
        assert actual == [extra(p, q, d)*m**6 for d in range(q+1)]
    # Check the two conditions together, directly on the bounded domain.
    for p, a in ((2, 3), (3, 2), (2, 2)):
        mod = p**a
        data = list(product(range(0, mod, p), repeat=6))
        for e in range(a):
            for f in range(e+1):
                histogram = Counter()
                for t in data:
                    rows = [[t[i], t[i+1]] for i in (0, 2, 4)]
                    rows += [[p**(a-e), 0], [0, p**(a-f)]]
                    i, j = factors(rows, p, a)
                    histogram[i, j] += 1
                    checks += 1
                for m in range(1, a-e+1):
                    for n in range(m, a+1):
                        actual = sum(c for (i, j), c in histogram.items() if i >= m and j >= n)
                        need = (len(data)//p**(6*(m-1)))*int(n+f <= a)
                        assert actual == need*extra(p, n-m, max(0, n+e-a))
    print("Column pairs by literal spans", pairs, "bounded rectangular kernels", checks)


def inverse(A, p, mod):
    n = len(A)
    B = [s+t for s, t in zip(A, ident(n))]
    for j in range(n):
        i = next(i for i in range(j, n) if B[i][j] % p)
        B[i], B[j] = B[j], B[i]
        c = pow(B[j][j], -1, mod)
        B[j] = [a*c % mod for a in B[j]]
        for i in range(n):
            if i != j:
                y = B[i][j]
                B[i] = [(x-y*z) % mod for x, z in zip(B[i], B[j])]
    C = [row[n:] for row in B]
    assert mul(C, A, mod) == ident(n)
    return C


def full_matrix(data, r):
    p = data["prime"]
    R = p**r
    w = 2*r
    out = []
    for i, (h, y) in enumerate(data["generators"]):
        row = []
        for j, (t, a) in enumerate(data["places"]):
            t, a = lift(t, a, p, w+(h if i == j else 0))
            d, b = value(y[:9], t), a*value(y[9:], t)
            u, rem = divmod(d+b, p**h if i == j else 1)
            assert not rem and u % p and (d-b) % p
            # A higher Fermat power puts the unit in 1+p^r.
            unit = u*pow(d-b, -1, R*R)
            x = pow(unit, p**(r-1)*(p-1), R*R)
            c, rem = divmod(x-1, R)
            assert not rem
            row.append(c*pow(h, -1, R) % R)
        out.append(row)
    assert [[z % (p*p) for z in row] for row in out] == local_matrix(data)[2]
    return out


def chart(M, y, J, p, mod):
    other = [i for i in range(9) if i not in J]
    N = [[(a-(y[i] if j == i else 0)) % mod for j, a in enumerate(row)]
         for i, row in enumerate(M)]
    K = inverse([[row[j] for j in other] for row in N[:6]], p, mod)
    Z = mul(K, [[-row[j] for j in J] for row in N[:6]], mod)
    X = [[0]*3 for _ in range(9)]
    for i, j in enumerate(J):
        X[j][i] = 1
    for i, j in enumerate(other):
        X[j] = Z[i]
    S = mul(N, X, mod)
    assert S[:6] == [[0]*3]*6
    CY = mul([[-row[i] for i in other] for row in N[6:]], K, mod)
    Yt = [v+w for v, w in zip(CY, ident(3))]
    deriv = [[-u*v for u, v in zip(a, b)] for a in Yt for b in zip(*X)]
    return X, S[6:], deriv


def recovered(M, start, J, z, T, p, r):
    # Fit a prescribed Schur residual rather than a kernel.
    X, S, L = chart(M, start, J, p, p)
    assert S == [[0]*3]*3
    K = inverse(L, p, p)
    target = [[-a*z[1]-b*z[2], a, b] for a, b in T]
    y = start[:]
    q = p
    for _ in range(1, r):
        _, S, _ = chart(M, y, J, p, p*q)
        error = [a-b for a, b in zip(sum(target, []), sum(S, []))]
        assert all(t % q == 0 for t in error)
        digit = mul(K, [[v//q] for v in error], p)
        y = [u+q*v[0] for u, v in zip(y, digit)]
        q *= p
    X, S, _ = chart(M, y, J, p, q)
    assert S == [[v % q for v in a] for a in target]
    x = [a[0] for a in mul(X, [[v] for v in z], q)]
    assert [x[i] for i in J] == z
    assert mul(M, [[t] for t in x], q) == [[a*b % q] for a, b in zip(x, y)]
    return x


def local_tests():
    rng = Random(820141)
    types = Counter()
    tested = failures = nroots = 0
    r = 6
    for p in PRIMES:
        data = json.loads((HERE/"local"/f"{p}.json").read_text(encoding="utf8"))
        M = full_matrix(data, r)
        E = Quotient(p, data["equation"])
        for g in data["slopes"]:
            E.invert(trim(g[:]))
        small_poly = gcd(E.f, E.sub(E.power([0, 1], p), [0, 1]), p)
        roots = [i for i in range(p) if value(small_poly, i) % p == 0]
        assert len(roots) == TYPES[p].count(1)
        nroots += len(roots)
        groups = []
        for row, u in zip(M, ident(9)):
            for sign in (-1, 1):
                groups.append([[sign]+u, [0]+row])
        for t in roots:
            y = [value(a, t) % p for a in data["slopes"]]
            assert all(y)
            for b in range(3):
                for zeros in combinations(range(9), b):
                    free = [i for i in range(9) if i not in zeros]
                    J = [free[0]]+list(zeros)+free[1:3-b]
                    for level in (1, 2, 4, r):
                        depths = [rng.randrange(1, r) for _ in zeros]+[0]*(2-b)
                        z = [1]+[p**a*rng.randrange(1, p) for a in depths]
                        T = [[rng.randrange(p**r)*p**level % p**r for _ in range(2)] for _ in range(3)]
                        if level == 2:
                            for row in T:
                                row[1] = row[0]*3 % p**r
                        x = recovered(M, y, J, z, T, p, r)
                        assert [i for i in range(9) if x[i] % p == 0] == list(zeros)
                        assert x[J[0]] == 1
                        for a in sorted({max(depths)+1, r}):
                            val = 0 if a == r else p**a
                            actual = coin(p, r, (0,)*10, groups, [val]+x, 0)
                            rel = T+[[p**(a-depths[0]), 0], [0, p**(a-depths[1])]]
                            expected = tuple(reversed(factors(rel, p, a)))
                            assert actual == expected and len(actual) == 2
                            types[actual] += 1
                            tested += 1
                        # At equality instead of strictness the smaller factor disappears.
                        assert len(coin(p, r, (0,)*10, groups, [p**max(depths)]+x, 0)) <= 1
                        failures += 1
    assert nroots == 9 and len(types) >= 10
    print("Six-digit local comparisons at", nroots, "rational planes", tested,
          "depth boundaries", failures, "factor types", len(types))


if __name__ == "__main__":
    bounds()
    formulas()
    small()
    local_tests()
