"""Rational incidence at the sixth silent pair.

Compute the regulator from Jacobi sums, without number field software.
All vectors, quotient-ring products and derivatives use exact arithmetic.
The global parameters are set once for each field.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations
from math import isqrt

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def field(conductor):
    global q, d, indices, p
    q = conductor
    d, p = {29: (14, 233), 79: (13, 1423), 163: (81, 8803)}[q]
    indices = range(d)


def prime(n):
    return n >= 2 and all(n % j for j in range(2, isqrt(n)+1))


def primitive(n):
    assert prime(n)
    return next(g for g in range(2, n) if len({pow(g, t, n) for t in range(n-1)}) == n-1)


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def rem(A):
    return [[x % p for x in row] for row in A]


def rowreduce(A, stop=None):
    A = rem(A)
    piv = []
    for j in range(len(A[0]) if stop is None else stop):
        a = len(piv)
        k = next((i for i in range(a, len(A)) if A[i][j]), None)
        if k is None:
            continue
        piv.append(j)
        A[a], A[k] = A[k], A[a]
        u = pow(A[a][j], -1, p)
        A[a] = [v*u % p for v in A[a]]
        for i, row in enumerate(A):
            if i != a and row[j]:
                A[i] = [(v-row[j]*z) % p for v, z in zip(row, A[a])]
    return A[:len(piv)], piv


def kernel(A):
    B, piv = rowreduce(A)
    n = len(A[0])
    out = []
    for j in range(n):
        if j not in piv:
            v = [0]*n
            v[j] = 1
            for i, row in zip(piv, B):
                v[i] = -row[j] % p
            out.append(v)
    return out


def mv(A, x):
    return [sum(t*s for t, s in zip(row, x, strict=True)) % p for row in A]


def tr(A):
    return [list(x) for x in zip(*A, strict=True)]


def mul(A, B):
    return tr([mv(A, x) for x in tr(B)])


def solve(A, B):
    n = len(A[0])
    C, piv = rowreduce([a+b for a, b in zip(A, B, strict=True)], n)
    assert len(piv) == len(A) == n
    X = [row[n:] for row in C]
    assert mul(A, X) == rem(B)
    return X


def regulator():
    a, g = primitive(q), primitive(p)
    w0 = pow(g, (p-1)//q, p)
    k = (q-1)//(2*d)
    assert (q-1) % (2*d) == (p-1) % q == 0 and k in (1, 3)
    H = [pow(a, j*2*d, q) for j in range(k)]
    P = [pow(a, (1 if k == 1 else 2)*i, q) for i in indices]
    assert len({t*h*sgn % q for t in P for h in H for sgn in (1, -1)}) == q-1
    logs = {pow(g, j, p): j for j in range(p-1)}
    J = Counter((logs[x]+logs[1-x+p]) % q for x in range(2, p))

    def conv(A, B):
        out = Counter()
        for i, x in A.items():
            for j, y in B.items():
                out[(i+j) % q] += x*y
        return out

    def exact_norm(A, v):
        # Work in the integral group ring, then kill Phi_q.
        C = conv(A, {(-i) % q: x for i, x in A.items()})
        assert C[0]-v == C[1] and all(C[j] == C[1] for j in range(1, q))

    exact_norm(J, p)
    N = {0: 1}
    for h in H:
        N = conv(N, {h*i % q: v for i, v in J.items()})
    exact_norm(N, p**k)

    def log(x):
        z = pow(x, p-1, p**2)
        assert z % p == 1
        return -(z//p) % p

    def evaluate(A, w, M):
        return sum(x*pow(w, i, M) for i, x in A.items()) % M

    def jacobi(t):
        M = p**3
        w = pow(w0, p**2*t, M)
        assert pow(w, q, M) == 1 and w % p != 1
        v, r, u = 0, 0, 1
        for h in H:
            z = pow(w, h, M)
            j = evaluate(J, z, M)
            e = int(j % p == 0)
            v += e
            r += log(j//p**e)
            u *= (1-z)*(1-pow(z, -1, M))
        return 2*v-k, 2*r % p, log(u)

    def direct(t):
        # Independently specialize the whole norm and its conjugate.
        M = p**(k+3)
        z = w0
        for _ in range(k+2):
            z = (z-(pow(z, q, M)-1)*pow(q*pow(z, q-1, M), -1, M)) % M
        assert pow(z, q, M) == 1 and z % p == w0
        f = evaluate(N, pow(z, t, M), M)
        b = evaluate(N, pow(z, -t, M), M)
        assert f*b % M == p**k
        e = next(i for i in range(k+1) if (f//p**i) % p)
        val = (f//p**e)*pow(b//p**(k-e), -1, p**2)
        # Extract the principal unit by dividing out the Teichmuller lift.
        u = val*pow(val, -p, p**2) % p**2
        return 2*e-k, (u-1)//p

    V, B, U = zip(*(jacobi(t) for t in P))
    A, L = [], []
    for i, t in enumerate(P):
        A.append([])
        L.append([])
        for j, u in enumerate(P):
            val, logratio = direct(t*u % q)
            sign = -1 if k == 1 and i+j >= d else 1
            assert val == sign*V[(i+j) % d] and logratio == sign*B[(i+j) % d] % p
            A[i].append(val)
            L[i].append(logratio)
    R = solve(A, L)
    E = [[U[(i+j) % d]-U[i] for i in indices] for j in range(1, d)]
    assert kernel(E) == [[1]*d] and kernel(R) == []
    assert R == [[R[0][(j-i) % d]*(-1 if k == 1 and j < i else 1) % p
                  for j in indices] for i in indices]
    expected = {29: [145, 110, 208, 14, 135, 162, 64, 199, 181, 217, 64, 128, 24, 108],
                79: [1171, 323, 917, 1168, 835, 314, 283, 842, 1381, 456, 937, 1257, 460],
                163: [8557, 2932, 5361, 1788, 7071, 4920, 4718, 5614, 1720, 344, 338, 8124,
                      1352, 4898, 1520, 5168, 5132, 2801, 7030, 4044, 5101, 1382, 3358, 609,
                      5782, 579, 6635, 7043, 8644, 5489, 2072, 2586, 2067, 8706, 6908, 5640,
                      2605, 7291, 6841, 258, 8666, 4596, 1279, 1704, 7412, 8711, 2891, 4557,
                      7284, 764, 634, 2963, 685, 2892, 520, 4151, 5205, 7942, 5222, 6651,
                      6450, 3689, 2430, 3079, 4709, 7666, 6121, 7926, 7355, 7297, 8274, 323,
                      1234, 1102, 7101, 2306, 1053, 7859, 7655, 298, 1707]}
    assert expected[q] == R[0]
    print("Jacobi", q, p, "generators", a, g, "root", w0, "R", R[0])
    return R


def parametrization(R, Z):
    S = [i for i in indices if i not in Z]
    h = kernel([[R[i][j] for j in S] for i in Z])
    assert len(h) == d-12
    X = []
    for v in h:
        x = [0]*d
        for i, t in zip(S, v):
            x[i] = t
        X.append(x)
    if q == 29:
        assert h == [[56, 57, 69, 97, 32, 194, 1, 0], [57, 113, 137, 22, 45, 12, 0, 1]]
        u, v = X
        y, z = mv(R, u), mv(R, v)
        assert all((u[i]*z[i]-v[i]*y[i]) % p for i in S)
    else:
        assert all(h[0])
    return S, X


def restriction(R, Z, S, x):
    y = mv(R, x)
    assert all(x[i] == y[i] == 0 for i in Z) and any(y)
    assert all(x[i] or y[i] for i in S)
    E = eye(d)
    M = [[(x[i]*v-y[i]*w) % p for v, w in zip(R[i], E[i])] for i in S]
    assert len(kernel(M)) == 6
    assert len(kernel(M+[E[i] for i in Z]+[R[i] for i in Z])) == 1
    B = kernel(M+[E[next(i for i in reversed(S) if x[i])]])
    assert len(B) == 5
    U, V = tr(B), tr([mv(R, z) for z in B])
    pairs = list(combinations(range(5), 2))
    L = [[(U[i][u]*V[i][v]-U[i][v]*V[i][u]) % p for u, v in pairs] for i in Z]
    N = kernel(L)
    assert len(N) == 4 and mul(L, tr(N)) == [[0]*4 for i in Z]
    return B, L, N


def wedge(N):
    mons = list(combinations_with_replacement(range(4), 2))
    rows = dict(zip(combinations(range(5), 2), tr(N)))
    out = []
    for i, j, k, l in combinations(range(5), 4):
        co = Counter()
        for x, y, sign in (((i, j), (k, l), 1), ((i, k), (j, l), -1), ((i, l), (j, k), 1)):
            for m, a in enumerate(rows[x]):
                for n, b in enumerate(rows[y]):
                    co[tuple(sorted([m, n]))] += sign*a*b
        out.append([co[t] % p for t in mons])
    return out


def poly_mul(f, g, h):
    n = len(h)-1
    co = [0]*(2*n-1)
    for i, x in enumerate(f):
        for j, y in enumerate(g):
            co[i+j] += x*y
    for j in range(2*n-2, n-1, -1):
        for i, x in enumerate(h[:-1]):
            co[j-n+i] -= co[j]*x
    return [z % p for z in co[:n]]


def poly_pow(f, e, h):
    if not e:
        return [1]
    if e == 1:
        return f
    g = poly_pow(f, e//2, h)
    u = poly_mul(g, g, h)
    return u if e % 2 == 0 else poly_mul(u, f, h)


def gcd_degree(f, g):
    f = [x % p for x in f]
    g = [x % p for x in g]
    while f and not f[-1]:
        f.pop()
    while g and not g[-1]:
        g.pop()
    while g:
        while len(f) >= len(g):
            a = f[-1]*pow(g[-1], -1, p)
            for i, x in enumerate(reversed(g), 1):
                f[-i] = (f[-i]-x*a) % p
            while f and not f[-1]:
                f.pop()
        f, g = g, f
    return len(f)-1


def splitting(h):
    if gcd_degree(h, [i*x for i, x in enumerate(h)][1:]):
        return ()
    vec = []
    t = [0, 1]
    for e in range(1, 6):
        t = poly_pow(t, p, h)
        g = t[:]
        g[1] -= 1
        n = gcd_degree(h, g) - sum(j for j in vec if e % j == 0)
        assert not (n % e) and n >= 0
        vec.extend([e]*(n//e))
    assert sum(vec) == 5
    return tuple(vec)


def quotient(rows):
    red, piv = rowreduce(rows)
    inds = [j for j in range(len(rows[0])) if j not in piv]
    return [[(-row[k] % p) for k in inds] if (row := red[piv.index(j)] if j in piv else None)
            else [int(k == j) for k in inds] for j in range(len(rows[0]))]


def artin(Q, shift=0):
    # Work in degrees two and three, with no choice of an affine chart
    # until the test of bijectivity of multiplication.
    m2, m3 = [list(combinations_with_replacement(range(4), e)) for e in (2, 3)]
    idx = [[m3.index(tuple(sorted((i,)+m))) for m in m2] for i in range(4)]
    cubics = []
    for ids in idx:
        for q0 in Q:
            v = [0]*20
            for j, x in zip(ids, q0):
                v[j] = x
            cubics.append(v)
    A, B = quotient(Q), quotient(cubics)
    if len(A[0]) != 5 or len(B[0]) != 5:
        return 'dimension'
    mult = [[[B[j][k] for k in range(5)] for j in ids] for ids in idx]
    if shift:
        # denominator t0 + i*t2 + i^2*t3 and primitive t1+i*t3
        for i, j, a in [(0, 2, shift), (0, 3, shift**2), (1, 3, shift)]:
            mult[i] = [[(x+a*y) % p for x, y in zip(v, w)]
                       for v, w in zip(mult[i], mult[j])]
    # For convenience form the inclusion matrix from the standard
    # quotient basis of degree two into the monomials.
    piv = rowreduce(Q)[1]
    free = [j for j in range(10) if j not in piv]
    assert [A[j] for j in free] == eye(5)
    mats = [tr([M[j] for j in free]) for M in mult]
    if kernel(mats[0]):
        return 'chart'
    op = [solve(mats[0], M) for M in mats]
    # Test a cyclic vector and read all ratios in the quotient ring.
    D = [1, 0, shift, shift**2]
    v = mv(tr(A), [(1 if i == j else 2)*D[i]*D[j] for i, j in m2])
    powers = [v]
    for _ in range(5):
        powers.append(mv(op[1], powers[-1]))
    T = tr(powers[:-1])
    if kernel(T):
        return 'generator'
    h = [(-x) % p for x, in solve(T, tr([powers[-1]]))]+[1]
    typ = splitting(h)
    if not typ:
        return 'repeated'
    coords = tr(solve(T, tr([mv(M, v) for M in op])))
    if shift:
        for i, j, a in [(0, 2, shift), (0, 3, shift**2), (1, 3, shift)]:
            coords[i] = [(x-a*y) % p for x, y in zip(coords[i], coords[j])]
    products = [poly_mul(coords[i], coords[j], h) for i, j in m2]
    assert mul(Q, products) == [[0]*5]*5
    return typ, h, coords


def det_poly(M, h):
    v = [0]*5
    for s in permutations(range(3)):
        sg = (-1)**sum(a > b for a, b in combinations(s, 2))
        w = poly_mul(poly_mul(M[0][s[0]], M[1][s[1]], h), M[2][s[2]], h)
        v = [(x+sg*y) % p for x, y in zip(v, w)]
    return v


def verify_gradient(Q, coords, h, shift):
    # Three independent differentials at every geometric point.
    J = []
    for row in Q:
        dr = [[0]*5 for i in range(4)]
        for c, (i, j) in zip(row, combinations_with_replacement(range(4), 2)):
            for a, b in [(i, j), (j, i)]:
                dr[a] = [(x+c*y) % p for x, y in zip(dr[a], coords[b])]
        J.append(dr)
    v = [1, 0, shift, shift**2]
    w = [0, 1, 0, shift]
    assert mv(tr(coords), v) == [1, 0, 0, 0, 0]
    assert mv(tr(coords), w) == [0, 1, 0, 0, 0]
    # Affine chart v.t = 1. Use the three coordinate vectors
    # corrected by multiples of the first one.
    M = [[[ (a-v[j]*b) % p for a, b in zip(row[j], row[0])]
          for j in (1, 2, 3)] for row in J]
    # No root of h is shared by every minor, tested as an ideal.
    ideal = []
    for rows in combinations(M, 3):
        f = det_poly(rows, h)
        ideal += [poly_mul(f, z, h) for z in eye(5)]
        if not kernel(ideal):
            return
    raise ArithmeticError("Jacobian rank below three")


def independent(h, typ, coords, N, L):
    # A second cycle test uses the dimension of the fixed subalgebra
    # under powers of the Frobenius matrix, plus exhaustive root tests.
    F = tr([eye(5)[0]]+[poly_pow([0, 1], p*j, h) for j in range(1, 5)])
    from math import gcd
    T = eye(5)
    for j in range(1, 7):
        T = mul(F, T)
        A = [[x-int(k == i) for k, x in enumerate(row)] for i, row in enumerate(T)]
        assert len(kernel(A)) == sum(gcd(j, m) for m in typ)

    def at(f, u):
        t = 0
        for x in reversed(f):
            t = (t*u+x) % p
        return t

    roots = [u for u in range(p) if at(h, u) == 0]
    assert len(roots) == typ.count(1)
    pairs = list(combinations(range(5), 2))
    for u in roots:
        z = mv(tr(N), [at(f, u) for f in coords])
        assert any(z) and not any(mv(L, z))
        table = [[0]*5 for i in range(5)]
        for (i, j), t in zip(pairs, z):
            table[i][j], table[j][i] = t, -t
        assert len(kernel(table)) == 3
    return len(roots)


def check_one(R, Z, S, x):
    _, L, N = restriction(R, Z, S, x)
    Q = wedge(N)
    for shift in (0, 1, 2):
        data = artin(Q, shift)
        if isinstance(data, str):
            continue
        typ, h, coords = data
        verify_gradient(Q, coords, h, shift)
        independent(h, typ, coords, N, L)
        return typ, h, shift
    raise ArithmeticError("No separating coordinate")


def rep(Z):
    return min(tuple(sorted((x-j) % d for x in Z)) for j in Z)


def line(R):
    Z = (0, 1, 2, 3, 4, 7)
    S, (u, v) = parametrization(R, Z)
    count, specials, first = Counter(), [], {}
    for i in range(p+1):
        x = u if i == p else [(a*i+b) % p for a, b in zip(u, v)]
        typ, h, sh = check_one(R, Z, S, x)
        if sh:
            specials.append((i, sh))
        first.setdefault(typ, (i, h))
        count[typ] += 1
    assert specials == [(39, 1), (111, 1)]
    assert [first[t][0] for t in sorted(first)] == [9, 23, 5, 7, 0, 3, 1]
    assert first[(5,)][1] == [34, 183, 35, 12, 117, 1]
    assert first[(1, 4)][1] == [148, 217, 170, 10, 42, 1]
    return count


def isolated(R):
    count, specials, first = Counter(), [], {}
    for Z in combinations(indices, 6):
        if Z != rep(Z):
            continue
        S, (u,) = parametrization(R, Z)
        typ, h, sh = check_one(R, Z, S, u)
        if sh:
            specials.append((Z, sh))
        first.setdefault(typ, (Z, h))
        count[typ] += 1
    assert not specials and first[(5,)][0] == (0, 1, 2, 3, 4, 8)
    assert first[(5,)][1] == [1074, 1009, 110, 477, 1048, 1]
    return count


if __name__ == "__main__":
    field(29)
    A = line(regulator())
    field(79)
    B = isolated(regulator())
    assert sorted(A) == sorted(B)
    assert [A[t] for t in sorted(A)] == [4, 16, 41, 38, 58, 41, 36]
    assert [B[t] for t in sorted(B)] == [1, 11, 23, 16, 35, 22, 24]
    assert sum(A[t] for t in A if 1 in t) == 157
    assert sum(13*B[t] for t in B if 1 not in t) == 598
    assert sum(t.count(1)*A[t] for t in A) == 246
    print("Frobenius cycles", [(t, A[t], B[t]) for t in sorted(A)])
    print("Descent holds on 157 of 234 discs and fails at 598 of 1716 isolated points")
