"""Two arithmetically equivalent CM fields at 101.

Use the two towers separately, including for local lifting. All polynomial
calculations below are over Z with coefficients in ascending order.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import prod

import octic
import partner

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

p = 101
F = [388, -417, 150, -21, 1]
P = [647, -378, 61, -3]
B = [333, -201, 36, -2]
T = [0, 1, 0, 0]
S = [[0, -1, -1, 1], [1, 0, -1, -1], [1, 1, 0, 1], [-1, 1, -1, 0]]
THETA = [1, 81, 71, 70]
ALPHA = [10, 11, 38, 43]
BETA = [6, 71, 37, 37]
UNITS = [[-3, 1, 0, 0], [47, -29, 3, 0], [79, -65, 15, -1]]
A_GEN = [
    (8, [-2461, -2336, -1944, -1688, -423, -319, -27, -18]),
    (8, [-1267, 944, -698, 610, -107, 117, -5, 7]),
    (8, [-663, 904, -272, 534, -1, 85, 3, 4]),
    (8, [327, 292, 332, 249, 107, 60, 9, 4]),
]
B_GEN = [
    (24, [16697680, -10659042, 2063981, -123486, 12553555, -10457718, 2715525, -205195]),
    (8, [-660, 527, -126, 9, 361, -244, 49, -3]),
    (24, [4818424, -3938932, 620589, -26036, 2553545, -899118, -260785, 39419]),
    (24, [-29803424, 23810926, -5241338, 343121, 42535083, -36339126, 8925123, -636357]),
]
A = [[33, 52, 18, 45], [65, 64, 61, 11], [73, 50, 3, 84], [41, 66, 43, 0]]
C = [[25, 40, 21, 57], [85, 29, 6, 15], [52, 88, 92, 41], [61, 46, 69, 55]]


def add(*terms):
    return [sum(row) for row in zip(*terms, strict=True)]


def prod_f(*terms):
    out = [1, 0, 0, 0]
    for b in terms:
        if isinstance(b, int):
            out = [b*x for x in out]
            continue
        a = [0]*7
        for i, x in enumerate(out):
            for j, y in enumerate(b):
                a[i+j] += x*y
        for i in (2, 1, 0):
            for j in range(4):
                a[i+j] -= a[i+4]*F[j]
        out = a[:4]
    return out


def field():
    assert all(p % i for i in range(2, 11))
    assert [octic.value(F, x) for x in [2, Fraction(5, 2), 3, 8, 9]] == [
        2, Fraction(-97, 16), 1, -4, 37]
    for n in (1, 2):
        for c in product(range(5), repeat=n):
            a = F[:]
            for i in range(4-n, -1, -1):
                for j in range(n):
                    a[i+j] -= a[i+n]*c[j]
            assert any(x % 5 for x in a[:n])
    assert [x % 2 for x in F] == [0, 1, 0, 1, 1]
    assert octic.norm(F, octic.derivative(F)) == 59**2*97 == 337657
    assert prod_f(T, P, P) == prod_f(388, B)
    assert octic.norm(F, B) == 97
    assert [octic.norm(F, u) for u in UNITS] == [1, -1, 1]
    s = add(prod_f(21), prod_f(-1, T))
    t = add(prod_f(150), prod_f(-1, T, s))
    u = add(prod_f(417), prod_f(-1, T, t))
    assert prod_f(u, T) == prod_f(388)
    h = add(B, prod_f(-1, s))
    v = add(prod_f(h, h), prod_f(-4, t))
    assert prod_f(v, v) == prod_f(64, u, B)
    assert (40**2-388) % p == 0
    for j, (r, a, b) in enumerate(zip(THETA, ALPHA, BETA)):
        assert octic.value(F, r) % p == (a*a+r) % p == (b*b+octic.value(B, r)) % p == 0
        assert (388*b-40*a*octic.value(P, r)) % p == 0
        matches = [e for e in product(*([0] if i == j else [-1, 1] for i in range(4)))
                   if sum(x*y for x, y in zip(e, ALPHA)) % p == b]
        assert matches == [tuple(row[j] for row in S)]
    assert len(set(THETA)) == 4 and all(ALPHA+BETA)
    print("Quartic discriminant", 337657, "labelled roots", THETA, ALPHA, BETA)


def group():
    # Exhaust the signed permutations compatible with both intertwiners.
    I = range(4)
    assert [[sum(S[i][k]*S[j][k] for k in I) for j in I] for i in I] == [
        [3*int(i == j) for j in I] for i in I]
    signed = list(product(I, (-1, 1)))
    W = [[int(x*y == S[i][j]) for j, y in signed] for i, x in signed]
    V = [[W[b][a]-int(i == j) for b, (j, y) in enumerate(signed)]
         for a, (i, x) in enumerate(signed)]
    assert octic.det(W) == -27 and octic.det(V) == -243
    for M, N in [(V, W), (W, V)]:
        assert [[sum(u*v for u, v in zip(r, c)) for c in zip(*N)] for r in M] == [
            [3*int(i == j) for j in range(8)] for i in range(8)]
    total = 0
    for f in permutations(I):
        z = prod(1 if f[i] < f[j] else -1 for i, j in combinations(I, 2))
        n = 0
        for e in product([-1, 1], repeat=4):
            if all(e[i]*S[i][j] == z*e[j]*S[f[i]][f[j]] for i in I for j in I):
                H = [i for i in I if i == f[i]]
                assert sum(2 for i in H if e[i] == 1) == sum(2 for i in H if e[i] == z)
                g = [signed.index((f[i], x*e[i])) for i, x in signed]
                h = [signed.index((f[i], x*z*e[i])) for i, x in signed]
                assert all(W[g[i]][h[j]] == W[i][j] for i in range(8) for j in range(8))
                n += 1
        assert n == 2
        total += n
    assert total == 48
    print("Integral intertwiner determinant", octic.det(W))
    print("Signed permutations and permutation character comparisons", total)


def root(f, r, q):
    m = p
    assert octic.value(f, r) % p == 0
    while m < q:
        m *= m
        r = (r-octic.value(f, r)*pow(octic.value(octic.derivative(f), r), -1, m)) % m
    assert octic.value(f, r) % q == 0
    return r % q


def compute(d, labels, gens, n):
    q = p**n
    mod = q*q*p**max(h for h, _ in gens)
    ts = [root(F, r, mod) for r in THETA]
    ys = [root([octic.value(d, t) % mod, 0, 1], a, mod) for t, a in zip(ts, labels)]

    def lg(x, k=0):
        u, r = divmod(x, p**k)
        assert r == 0 and u % p
        m = pow(u, (p-1)*p**(n-1), q*q)-1
        assert m % q == 0
        return m//q

    U = [[lg(octic.value(h, t)) for t in ts] for h in UNITS]
    assert all(sum(r) % q == 0 for r in U)
    R = []
    for i, (h, g) in enumerate(gens):
        if d == T:
            a, b = [[(-1)**j*x for j, x in enumerate(g[k::2])] for k in [0, 1]]
        else:
            a, b = g[:4], g[4:]
        assert octic.norm(F, add(prod_f(a, a), prod_f(d, b, b))) == p**h
        pos = [lg(octic.value(a, t)+y*octic.value(b, t), h if i == j else 0)
               for j, (t, y) in enumerate(zip(ts, ys))]
        neg = [lg(octic.value(a, t)-y*octic.value(b, t)) for t, y in zip(ts, ys)]
        assert sum(pos+neg) % q == 0
        R.append([(x-y)*pow(h, -1, q) % q for x, y in zip(pos, neg)])
    return U, R, [x % q for x in ys]


def main():
    field()
    group()
    for n in [1, 5]:
        q = p**n
        U, M, a = compute(T, ALPHA, A_GEN, n)
        V, N, b = compute(B, BETA, B_GEN, n)
        assert U == V
        assert octic.mul([a], S, q) == [b]
        assert octic.mul(M, S, q) == octic.mul(S, N, q)
        assert octic.det(M) % q == octic.det(N) % q
        assert octic.det(M) % p == 95
        assert octic.det([r[:-1] for r in U]) % p == 89
        print("Common plus minor and minus determinant modulo", q,
              octic.det([r[:-1] for r in U]) % q, octic.det(M) % q)
        for R, expected, minors, frame, delta, roots in (
                (M, A, [22, 98, 63, 90, 92, 60], [[74, 18], [75, 32]], 94, []),
                (N, C, [27, 58, 24, 22, 45, 47], [[65, 90], [47, 77]], 96, [46, 55])):
            assert [[x % p for x in r] for r in R] == expected
            Z, disc = octic.chart(R, q)
            assert [[x % p for x in r] for r in Z] == frame and disc % p == delta
            if n == 1:
                pairs = [[e, r] for e, r in zip(octic.ident(4), R)]
                assert [octic.det(x+y) % p for x, y in combinations(pairs, 2)] == minors
                assert [x for x in range(p) if x*x % p == delta] == roots
                assert octic.plucker(R, p) == len(partner.planes(R, p)) == len(roots)
                print("R", R, "normal form", Z, "discriminant", disc, "square roots", roots)


if __name__ == "__main__":
    main()
