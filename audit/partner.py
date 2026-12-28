"""A second octic field with the same signed representation.

Compute all eight generator norms and logarithms from the tower
relations in this field. Compare to the first field only afterwards.
"""
from itertools import combinations
import octic

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

G = [29, 0, 94, 0, 87, 0, 18, 0, 1]
F = [29, -94, 87, -18, 1]
UNITS = [[6, -9, 1], [4, -7, 1], [-1, 6, -7, 1]]
GENERATORS = {
    509: [
        (296, 1, [1, 1, 0, 0, -1, 2, -1, 1]),
        (263, 2, [-1, 0, 1, 0, 3, -2, 2, -2]),
        (492, 2, [1, 2, 1, 0, 1, 2, 2, 0]),
        (303, 2, [-1, 0, -1, 0, -2, -1, -3, 1]),
    ],
    1619: [
        (121, 4, [-14, 25, 10, -7, 23, 3, 5, 2]),
        (1562, 4, [-28, 15, -8, 15, -3, 5, -7, 6]),
        (807, 2, [2, -5, -4, 2, 2, 0, 1, 0]),
        (1436, 2, [4, -2, 3, -3, 2, -1, 1, 0]),
    ],
}


def product_matrix(x):
    """Basis 1,w,v,wv,b,wb,vb,wvb. Reduce w^2=w+1, v^2=3+2w,
    b^2=-4-w+2v. Columns are products by x."""
    T = [[0]*8 for _ in range(8)]

    def put(j, a, b, c, n):
        if c >= 2:
            put(j, a, b, c-2, -4*n)
            put(j, a+1, b, c-2, -n)
            put(j, a, b+1, c-2, 2*n)
        elif b >= 2:
            put(j, a, b-2, c, 3*n)
            put(j, a+1, b-2, c, 2*n)
        elif a >= 2:
            put(j, a-1, b, c, n)
            put(j, a-2, b, c, n)
        else:
            T[a+2*b+4*c][j] += n

    for i, n in enumerate(x):
        for j in range(8):
            put(j, i % 2+j % 2, (i//2) % 2+(j//2) % 2, i//4+j//4, n)
    return T


def lift(p, r, q):
    assert octic.value(G, r) % p == 0
    m = p
    while m < q:
        m *= m
        r = (r-octic.value(G, r)*pow(octic.value(octic.derivative(G), r), -1, m)) % m
    assert octic.value(G, r) % q == 0
    return r % q


def basis(r, q):
    w = (11-(r*r+4)**2)*pow(2*r*r+1, -1, q) % q
    v = (r*r+4+w)*pow(2, -1, q) % q
    assert (w*w-w-1) % q == (v*v-3-2*w) % q == 0
    return [i*j*k % q for i in [1, r] for j in [1, v] for k in [1, w]]


def tables(p, n):
    # Use high powers instead of the series in octic.logs.
    q = p**n
    g = GENERATORS[p]
    mod = q*q*p**max(h for _, h, _ in g)
    roots = [lift(p, r, mod) for r, _, _ in g]
    assert len({a*r % p for r in roots for a in [-1, 1]}) == 8
    plus = [basis(t, mod) for t in roots]
    minus = [basis(-t, mod) for t in roots]

    def log(a, v):
        assert a % p**v == 0
        u = a//p**v
        assert u % p != 0
        m = pow(u, (p-1)*p**(n-1), q*q)-1
        assert m % q == 0
        return m//q

    U = [[log(octic.value(h, -t*t), 0) for t in roots] for h in UNITS]
    assert all(sum(r) % q == 0 for r in U)
    R = []
    for i, (r, h, x) in enumerate(g):
        assert octic.det(product_matrix(x)) == p**h
        pos = [log(sum(a*b for a, b in zip(x, y)), h if i == j else 0)
               for j, y in enumerate(plus)]
        neg = [log(sum(a*b for a, b in zip(x, y)), 0) for y in minus]
        assert sum(pos+neg) % q == 0
        R.append([(a-b)*pow(h, -1, q) % q for a, b in zip(pos, neg)])
    return U, R


def transform(p, n):
    q = p**n
    first = [octic.lift(r, p, n) for r, h, x in octic.GENERATORS[p]]
    y = [-t*t % q for t in first]
    parts = []
    for j in range(1, 4):
        k, l = [a for a in range(1, 4) if a != j]
        if (y[0]*y[j]+y[k]*y[l]-8) % q == 0:
            parts.append([(0, j), (k, l)])
    assert len(parts) == 1
    S = [[0]*4 for _ in range(4)]
    for i, j in parts[0]:
        S[i][i] = S[i][j] = S[j][i] = 1
        S[j][j] = -1
    assert [sum(x*y for x, y in zip(r, first)) % q for r in S] == [
        lift(p, t, q) for t, _, _ in GENERATORS[p]]
    return S


def planes(A, p):
    # Work directly with the two transversal equations in the chart.
    rows = [[e, a] for e, a in zip(octic.ident(4), A)]
    B = octic.inverse(rows[0]+rows[1], p)
    C = octic.mul(rows[2], B, p)
    P = octic.inverse([r[:2] for r in C], p)
    Q = octic.inverse([r[2:] for r in C], p)
    out = []
    for t in range(p+1):
        v = [[1], [t]] if t != p else [[0], [1]]
        x, y = octic.mul(P, v, p), octic.mul(Q, v, p)
        frame = octic.mul(B, [[u[0], 0] for u in x]+[[0, u[0]] for u in y], p)
        if all(octic.det(octic.mul(pair, frame, p)) % p == 0 for pair in rows):
            out.append(frame)
    return out


def main():
    assert all(octic.norm(F, u) == 1 for u in UNITS)
    for p in GENERATORS:
        for n in [1, 5]:
            q = p**n
            U, A = tables(p, n)
            S = transform(p, n)
            original = octic.logs(p, n)[1]
            assert octic.mul(original, S, q) == octic.mul(S, A, q)
            assert (octic.det(A)-octic.det(original)) % q == 0
            T, disc = octic.chart(A, q)
            if n != 1:
                continue
            plus = octic.det([r[:-1] for r in U]) % p
            pairs = [[e, r] for e, r in zip(octic.ident(4), A)]
            minors = [octic.det(a+b) % p for a, b in combinations(pairs, 2)]
            print("Partner", p, "plus", plus, "minus", octic.det(A) % p)
            print("Minors", minors, "T", T, "disc", disc)
            print("R", A)
            print("U", U)
            print("detT", octic.det(T) % p, "detI", (1+octic.det(T)-T[0][0]-T[1][1]) % p)
            assert all(minors) and plus and octic.det(A) % p
            assert octic.plucker(A, p) == len(planes(A, p)) == 2
            crosses = [octic.det([r+s for r, s in zip(X, octic.mul(S, Y, p))]) % p
                       for X in planes(original, p) for Y in planes(A, p)]
            roots = [i for i in range(p) if i*i % p == disc]
            assert (plus, minors, T, disc, roots, crosses) == {
                509: (107, [228, 442, 93, 249, 167, 160],
                      [[234, 107], [106, 153]], 11, [198, 311], []),
                1619: (332, [523, 1053, 1004, 719, 1257, 1443],
                       [[1178, 4], [599, 1489]], 1070, [381, 1238],
                       [462, 1284, 823, 1387]),
            }[p]
            print("Square roots", roots, "cross determinants", crosses)


if __name__ == "__main__":
    main()
