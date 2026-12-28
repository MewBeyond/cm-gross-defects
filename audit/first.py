"""One parameter, a pair of Fourier modes and a cyclic field of degree 162.

All computations are in integers and finite fields. In the first check
we interpolate whole minors, so roots outside the test field and their
multiplicities contribute to the gcd as well.
"""
from itertools import product
from random import Random

import decic as C
import descent as D
import octic as O

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def trim(a):
    while a and not a[-1]:
        a.pop()
    return a


def common(a, b):
    p = D.p
    a, b = trim(a[:]), trim(b[:])
    while b:
        while len(a) >= len(b):
            h, k = a[-1]*pow(b[-1], -1, p) % p, len(a)-len(b)
            for i, v in enumerate(b):
                a[k+i] = (a[k+i]-h*v) % p
            trim(a)
        a, b = b, a
    return [v*pow(a[-1], -1, p) % p for v in a]


def edge():
    # Normalize the first frequency to zero and the difference to one.
    # Test every normalized direction with both coefficients nonzero
    # in the first four small fields, then use sparse and dense cases.
    rng = Random(8803)
    total = exceptional = 0
    for d, p in [(2, 3), (3, 7), (4, 5), (6, 7), (5, 11),
                 (7, 29), (8, 17), (9, 19), (10, 31), (11, 23), (12, 13)]:
        D.p = p
        I = range(d)
        z = pow(D.primitive(p), (p-1)//d, p)
        F = [[pow(z, i*j, p) for j in I] for i in I]
        G = D.solve(F, D.eye(d))
        L = D.solve([[pow(i, j, p) for j in I] for i in I], D.eye(d))
        if d <= 4 or d == 6:
            samples = ([1, b, *c] for b in range(1, p) for c in product(range(p), repeat=d-2))
        else:
            samples = [[1, 1]+[0]*(d-2), [1]*d, [1, p-1]+[0]*(d-2)]
            samples += [[1, rng.randrange(1, p)] +
                        [rng.randrange(p) if rng.randrange(2) else 0 for _ in range(d-2)]
                        for _ in range(33)]
        P = [[[F[i][k]*G[k][j] % p for j in I] for i in I] for k in range(2)]
        for c in samples:
            x = D.mv(F, c)
            # Delete the first input variable in the Fourier basis.
            cols = [row[1:] for row in F]
            T = [D.mul(C.wedge(B, x), cols) for B in P]
            U, V = [D.mul(G, M) for M in T]
            assert U[1] == [p-1]+[0]*(d-2) and V[1] == [1]+[0]*(d-2)
            # The observation rows at the second projector. In Fourier
            # variables M sends y to shift(c*y_1 - c_1*y).
            R = [[(c[i-1]*(j == 1)-c[1]*(j == (i-1) % d)) % p for j in I] for i in I]
            rows = [D.eye(d)[0]]
            for _ in range(d-2):
                rows.append(D.mv(D.tr(R), rows[-1]))
            assert O.det(rows+[D.eye(d)[1]]) % p

            values = []
            for t in I:
                M = D.rem([[u+t*v for u, v in zip(a, b)] for a, b in zip(*T)])
                values.append([O.det(M[:k]+M[k+1:]) % p for k in I])
            polynomials = D.tr(D.mul(L, values))
            h = []
            for f in polynomials:
                h = common(h, f)
                if h == [1]:
                    break
            assert h in ([1], [p-1, 1])
            assert (len(h) == 2) == all(y == 0 for y in values[1])
            total += 1
            exceptional += len(h) == 2
    print("Two modes, maximal minor gcds, simple common roots", total, exceptional)


def linear():
    # Check every linear form on the three independent diagonal entries
    # by actually evaluating its whole plane, not by matching pairs.
    p = D.p = 7
    z = pow(D.primitive(p), 2, p)
    F = [[pow(z, i*j, p) for j in range(3)] for i in range(3)]
    G = D.solve(F, D.eye(3))
    vectors = [[0]*i+[1]+list(a) for i in range(3)
               for a in product(range(p), repeat=2-i)]
    planes = [[k for k, v in enumerate(vectors) if D.mv([h], v) == [0]] for h in vectors]
    cases = hits = 0
    for c in vectors:
        x = D.mv(F, c)
        bad = set()
        for k, v in enumerate(vectors):
            B = D.mul([[t*s % p for t, s in zip(row, v)] for row in F], G)
            if len(D.kernel(C.wedge(B, x))) > 1:
                bad.add(k)
        for h, plane in zip(vectors, planes):
            cases += 1
            if bad.issuperset(plane):
                hits += 1
                assert sum(h) == p and h.count(0) == 1
                assert c[h.index(0)] == 0
    assert hits == 3*(p+1)
    print("Direction and plane pairs, linear factors", cases, hits)


def blocks():
    c = (0, 1, 2, 3, 5, 7, 11, 13, 17)
    D.p = 101
    for d in range(5, 10):
        M = [[c[(i-j) % d] for j in range(5)] for i in range(5)]
        U = D.kernel([D.eye(5)[0], M[0], D.eye(5)[1], M[1]])
        assert len(U) == 1 and len(D.kernel(C.wedge(M, U[0]))) == 2
        for i in (0, 1):
            C.cubic(M, i)
    print("Five consecutive coordinates, 5 specializations, 10 smooth cubics")


def cyclotomic():
    D.field(163)
    p, m = D.p, 27
    g = D.primitive(p)
    z = pow(g, (p-1)//m, p)
    assert p == 8803 and g == 2 and pow(g, (p-1)//163, p) == 4884 and z == 2726
    assert len({pow(z, i, p) for i in range(m)}) == m
    R = D.regulator()
    # Remove the signed return and compute all restricted blocks.
    T = [[(-v if (i+j) % 2 else v) % p for j, v in enumerate(row)]
         for i, row in enumerate(R)]
    assert all(T[i][j] == T[0][(j-i) % 81] for i in D.indices for j in D.indices)

    def block(k):
        B = [[sum(T[i][3*l+j]*pow(z, k*l, p) for l in range(m)) % p
              for j in range(3)] for i in range(3)]
        for n in range(3):
            v = [int(i % 3 == n)*pow(z, k*(i//3), p) % p for i in D.indices]
            assert D.mv(T, v) == [B[i % 3][n]*pow(z, k*(i//3), p) % p for i in D.indices]
        assert len(set(B[i][i] for i in range(3))) == 1
        return B

    M = block(0)
    assert M[0] == [5672, 6570, 7765]
    a, b, c = M[0][0], M[0][1], M[1][0]
    s = -M[2][0]*pow(M[2][1], -1, p) % p
    assert s == 4993
    Q, split = [], []
    for k in range(1, m):
        N = block(k)
        A, B, E = N[0][0], N[0][1], N[1][0]
        l, r, t = -(A-a)*b % p, ((A-a)**2+b*c-B*E) % p, -(A-a)*c % p
        assert l*t*B*E*(r*r-4*l*t) % p and (l*s*s+r*s+t) % p
        Q.append(r*pow(l, -1, p) % p)
        assert t*pow(l, -1, p) % p == c*pow(b, -1, p) % p
        if pow(r*r-4*l*t, (p-1)//2, p) == 1:
            split.append(k)
    assert len(set(Q)) == 26
    assert Q == [3878, 6265, 3129, 7238, 8290, 992, 7814, 6648, 1928, 7701, 5079, 97, 6936,
                 225, 2067, 4160, 7689, 4923, 770, 4466, 7111, 1121, 49, 5061, 3992, 6012]
    assert split == [1, 9, 11, 13, 14, 16, 18, 21, 24]
    roots = [i for i in range(1, p) if -(i+c*pow(b*i, -1, p)) % p in Q]
    assert roots == [268, 453, 1424, 1427, 1888, 2297, 2481, 2837, 3037,
                     3427, 4038, 4615, 5664, 6055, 6097, 6691, 6755, 6881]
    # Verify the actual 81-column ranks independently at every special
    # residue, the two endpoints and three ordinary values.
    for u in [None, 0, 1, 2, 3, s, *roots]:
        x = ([1, u, 0] if u is not None else [0, 1, 0])*m
        W = C.wedge(T, x)
        silent = [i for i, y in enumerate(D.mv(T, x)) if y == 0 and x[i] == 0]
        assert silent == (list(range(2, 81, 3)) if u == s else [])
        assert len(D.kernel(W)) == (27 if u == s else 1+int(u in roots))
        assert len(D.kernel(W+[v for i in silent for v in (D.eye(81)[i], T[i])])) == 1+int(u in roots)
    print("Degree 162, order-27 root, silent point, split indices", z, s, split)
    print("Eighteen positive directions, residue parameters", roots)


if __name__ == "__main__":
    edge()
    linear()
    blocks()
    cyclotomic()
