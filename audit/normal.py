"""Independent sign changes in degree 10 and degrees 26 and 28.

The input elements are integers in a normal basis of Gaussian periods
and its product by an integral quadratic generator. Verify positivity,
norms, valuation equations and the marked Grassmannian sections.
"""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path
from math import gcd, comb

import descent as D
from quintics import full_line, TYPES
from octic import det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b, strict=True))


def mult(A, B):
    return [[dot(a, b) for b in zip(*B)] for a in A]


def plus(A, B):
    return [[x+y for x, y in zip(a, b, strict=True)] for a, b in zip(A, B, strict=True)]


def regulator(q):
    data = json.loads(Path(__file__).with_name(f"periods{q}.json").read_text())
    d, p, w, n = (data[key] for key in ("d", "p", "w", "n"))
    assert (data["q"], d, n, p, w) == {
        29: (29, 14, 5935837, 1282033, 343281),
        53: (53, 13, 940327, 2526299, 215742)
    }[q]
    R, vdet = period_data(data)
    assert (vdet, det(R) % p) == {29: (106496, 857725), 53: (7942144, 2495784)}[q]
    print("q, p, Norm, det V, det R", q, p, n, vdet, det(R) % p)
    print("first row", R[0])
    return R


def period_data(data):
    q, d, p, w, n = (data[key] for key in ("q", "d", "p", "w", "n"))
    a, b, r = (data[key] for key in ("a", "b", "r"))
    assert all(D.prime(x) for x in (q, p, n)) and n != q != p != n
    assert D.primitive(q) == 2 and p % q == 1 and w != 1 and pow(w, q, p) == 1
    D.p, D.q, D.d, D.indices = p, q, d, range(d)
    I = range(d)
    h = (q-1)//d
    H = sorted(pow(2, i*d, q) for i in range(h))
    assert q-1 in H and n % q in H
    E = [[x*pow(2, i, q) % q for x in H] for i in I]
    assert sorted(sum(E, [])) == list(range(1, q))

    def entry(u, v):
        table = Counter((x+y) % q for x in u for y in v)
        assert all(len({table[x] for x in z}) == 1 for z in E)
        return [table[z[0]]-table[0] for z in E]

    T = [[entry(x, y) for y in E] for x in E]

    def act(u):
        return [[dot(u, col) for col in zip(*t)] for t in T]

    A, B = act(a), act(b)
    assert det(A) == n
    # The periods have trace -1. Test positivity without approximating roots.
    G = [[-sum(t) for t in row] for row in T]
    assert det(G) == q**(d-1)
    M = mult(A, G)
    assert M == D.tr(M) and all(det([x[:k] for x in M[:k]]) > 0 for k in range(1, d+1))
    C = plus(A, mult(B, B))
    assert all(x % 4 == 0 for row in C for x in row)
    C = [[x//4 for x in row] for row in C]
    assert C == act([-sum(row) for row in zip(*C)])

    def norm(z):
        X, Y = act(z[:d]), act(z[d:])
        N = plus(mult(X, X), mult(Y, plus(mult(B, X), mult(C, Y))))
        v = det(N)
        # Independent determinant in twice the degree.
        full = [x+y for x, y in zip(X, Y)] + [
            [-u for u in x]+y for x, y in zip(mult(C, Y), plus(X, mult(B, Y)))]
        assert det(full) == v
        return v

    mod = p**4
    t = pow(w, p**3, mod)
    assert pow(t, q, mod) == 1 and t % p == w
    g = [sum(pow(t, j, mod) for j in row) % mod for row in E]
    vecs = [g[i:]+g[:i] for i in I]
    assert not D.kernel(vecs)

    def root(r0, v):
        f = dot(a, v)
        assert (r0*r0+f) % p == 0 and r0 % p != 0
        u = r0
        for _ in range(2):
            u = (u-(u*u+f)*pow(2*u, -1, mod)) % mod
        assert (u*u+f) % mod == 0 and u % p == r0
        return u

    roots = [root(i, v) for i, v in zip(r, vecs, strict=True)]
    mu = [dot(b, v) for v in vecs]

    def log(u):
        assert u % p
        y = pow(u, p-1, p**2)
        teich = pow(u, p, p**2)
        assert y % p == 1 and pow(teich, p, p**2) == teich
        val = -(y//p) % p
        assert (u*pow(teich, -1, p**2)-1) % p**2 == val*p
        return val

    units = []
    for z in E:
        v = 1
        for j in z:
            v = v*(1-pow(t, j, mod)) % mod
        units.append(log(v))
    logs = [[(units[(j+i) % d]-units[j]) % p for j in I] for i in range(1, d)]
    assert D.kernel(logs) == [[1]*d]

    def loc(z, i, s):
        u = (mu[i]+s*roots[i])*pow(2, -1, mod)
        x = (dot(z[:d], vecs[i])+u*dot(z[d:], vecs[i])) % mod
        e = next(j for j in range(3) if (x//p**j) % p)
        return e, log(x//p**e)

    V, L = [], []
    assert len(data["elements"]) == d
    for z in data["elements"]:
        assert len(z) == 2*d
        pairs = [(loc(z, i, 1), loc(z, i, -1)) for i in I]
        v = sum(x[0]+y[0] for x, y in pairs)
        assert v in (d, 2*d) and norm(z) == p**v
        if q == 11:
            assert v == d and all(x[0]+y[0] == 1 for x, y in pairs)
        V.append([x[0]-y[0] for x, y in pairs])
        L.append([(x[1]-y[1]) % p for x, y in pairs])
    R = D.solve(V, L)
    assert not D.kernel(R) and det(V) % p and det(R) % p
    return R, det(V)


def slice_space(R, Z):
    S = [i for i in D.indices if i not in Z]
    p, d = D.p, D.d
    b = D.kernel([[R[i][j] for j in S] for i in Z])
    assert len(b) == d-12
    X = []
    for v in b:
        x = [0]*d
        for i, y in zip(S, v, strict=True):
            x[i] = y
        X.append(x)
    if d == 14:
        assert [u[-2:] for u in b] == D.eye(2)
        u, v = X
        y, z = D.mv(R, u), D.mv(R, v)
        assert all((u[i]*z[i]-v[i]*y[i]) % p for i in S)
    else:
        assert all(b[0])
    return S, X


def sections(R, Z, S, x):
    _, L, N = D.restriction(R, Z, S, x)
    Q = D.wedge(N)
    a = D.artin(Q)
    shift = 0
    if isinstance(a, str):
        assert D.p == 1282033 and Z == (4, 7, 8, 9, 10, 11) and a == "generator"
        shift = 1
        a = D.artin(Q, shift)
    assert not isinstance(a, str), a
    typ, h, coords = a
    D.verify_gradient(Q, coords, h, shift)
    assert D.mul([[1, 0, shift, shift**2], [0, 1, 0, shift]], coords) == D.eye(5)[:2]
    F = D.tr([D.poly_pow([0, 1], j*D.p, h)+[0]*(4 if not j else 0) for j in range(5)])
    B = D.eye(5)
    for j in range(1, 6):
        B = D.mul(B, F)
        C = [[a-int(i == k) for i, a in enumerate(row)] for k, row in enumerate(B)]
        assert len(D.kernel(C)) == sum(gcd(j, k) for k in typ)
    return typ, h, shift


def allblocks(R):
    d = D.d
    count = Counter()
    E = set(range(d))
    special = []
    for b in combinations(range(d), 13):
        U = [[R[i][j] for j in b] for i in b]
        D.d, D.indices = 13, range(13)
        assert not D.kernel(U)
        for omit in combinations(range(13), 6):
            S, (x,) = slice_space(U, omit)
            assert all(dot([R[i][j] for j in b], x) % D.p for i in E-set(b))
            typ, h, shift = sections(U, omit, S, x)
            if shift:
                special.append((tuple(sorted(E-set(b))), tuple(b[i] for i in omit)))
            if d == 13 and omit == (0, 1, 2, 3, 4, 12):
                assert typ == (5,) and h == [1635790, 367001, 1287249, 141430, 1477965, 1]
            count[typ] += 1
    D.d, D.indices = d, range(d)
    assert special == ([] if d == 13 else [((8,), (4, 7, 9, 10, 11, 12))])
    assert sum(count.values()) == comb(d, 13)*comb(13, 6)
    assert [count[t] for t in TYPES] == {
        13: [16, 152, 245, 217, 418, 299, 369],
        14: [212, 2104, 3903, 3016, 5991, 3943, 4855]
    }[d]
    hits = sum(n for t, n in count.items() if 1 in t)
    planes = sum(t.count(1)*v for t, v in count.items())
    assert (hits, planes) == {13: (1048, 1661), 14: (15226, 24185)}[d]
    print("half-degree", d, "directions", sum(count.values()), "hits", hits, "flags", planes)
    print("types", [count[t] for t in TYPES])
    return count


def affine(R):
    Z = tuple(range(6))
    S, (u, v) = slice_space(R, Z)
    assert u[6:] == [285067, 528153, 306626, 194955, 309624, 864759, 1, 0]
    assert v[6:] == [942122, 107216, 1018009, 1108454, 897395, 440200, 0, 1]
    assert sections(R, Z, S, v) == (
        (1, 4), [250546, 700951, 1033302, 1185440, 966279, 1], 0)
    assert sections(R, Z, S, [(a+b) % D.p for a, b in zip(u, v)]) == (
        (5,), [817686, 1069013, 1245463, 746245, 1116422, 1], 0)
    assert sections(R, Z, S, [(4*a+b) % D.p for a, b in zip(u, v)])[0] == (1, 1, 1, 2)


def branch(R):
    import cover as C
    C.p, C.Z = D.p, tuple(range(6))
    N = C.pencil(R, slice_space)
    disc, projections = C.projections(N)
    linear = [168688, 1193223]
    factors = [[D.p-t, 1] for t in linear]
    for factor in factors:
        disc, rest = C.divmodp(disc, factor)
        assert rest == []
    large = C.component_degrees(disc)
    assert sorted(large) == [17, 28, 54, 67]
    factors.extend(large.values())
    for F in projections:
        types = [C.residue_cubic(h, F) for h in factors]
        assert types == [(3,), (1, 2), (1, 2), (1, 2), (1, 2), (3,)]
    print("Simple sheets", types)
    for f in range(1, 600):
        u = sum(len(h)-1 for h, t in zip(factors, types, strict=True)
                if f % (len(h)-1) == 0 and all(f % (k*(len(h)-1)) for k in t))
        assert u == (0 if f % 3 == 0 else 1+67*int(f % 67 == 0))
    return projections


if __name__ == "__main__":
    allblocks(regulator(53))
    mat = regulator(29)
    allblocks(mat)
    affine(mat)
    full_line(branch(mat), D.p)
