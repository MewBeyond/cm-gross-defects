"""Iterated binary invariants for the one-factor tails."""
from itertools import combinations, product
from math import comb
import json
from random import Random
import re

from deep import PRIMES, HERE, full_matrix, ident, inverse
from etale import gcd
from octic import value

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def transform(a, n, pos, mat, p):
    """Change one axis, all arrays in row-major order."""
    h = 1
    for t in n[pos+1:]:
        h *= t
    m = n[pos]
    k = len(mat)
    b = [0]*(len(a)//m*k)
    for i in range(0, len(a), h*m):
        for j in range(h):
            c = a[i+j:i+j+h*m:h]
            for u, row in enumerate(mat):
                b[i//m*k+j+h*u] = sum(x*y for x, y in zip(row, c)) % p
    n[pos] = k
    return b


def vand(t, u, p):
    return [[pow(x, i, p) for i in range(u)] for x in range(t)]


def interpolate(a, d, k, p):
    n = [d+1]*k
    v = inverse(vand(d+1, d+1, p), p, p)
    for i in range(k):
        a = transform(a, n, i, v, p)
    return a


def contract(a, d, k, p):
    """Quadratic SL2 invariant of the first variable."""
    n = [d+1]*k
    v = vand(2*d+1, d+1, p)
    for i in range(1, k):
        a = transform(a, n, i, v, p)
    size = (2*d+1)**(k-1)
    signs = [(-1)**j*pow(comb(d, j), -1, p) for j in range(d+1)]
    b = [sum(a[j*size+i]*a[(d-j)*size+i]*signs[j] for j in range(d+1)) % p
         for i in range(size)]
    return interpolate(b, 2*d, k-1, p)


def determinant(A, p):
    A = [row[:] for row in A]
    d = 1
    for j in range(len(A)):
        i = next((i for i in range(j, len(A)) if A[i][j] % p), None)
        if i is None:
            return 0
        if i != j:
            A[i], A[j] = A[j], A[i]
            d = -d
        h = A[j][j] % p
        d = d*h % p
        v = pow(h, -1, p)
        for i in range(j+1, len(A)):
            if A[i][j] % p:
                u = A[i][j]*v % p
                for k in range(j+1, len(A)):
                    A[i][k] = (A[i][k]-u*A[j][k]) % p
    return d


def gram(M, p):
    """From five lines and the remaining four pairs obtain their Gram matrix."""
    U = ident(9)
    a = []
    for i, j in combinations(range(5, 9), 2):
        # Multilinear interpolation of the determinant by row selection.
        z = []
        for choice in product(range(2), repeat=5):
            R = [[U, M][b][s] for s, b in enumerate(choice)]
            z.append(determinant(R+[U[i], M[i], U[j], M[j]], p))
        n = [2]*5
        for s in range(5):
            z = transform(z, n, s, vand(5, 2, p), p)
        a.append(z)
    g = []
    for t, u, v, w, x, y in zip(*a):
        A, B, C = t*y, u*x, v*w
        g.append(((A-B-C)**2-4*B*C) % p)
    return interpolate(g, 4, 5, p)


def specialize(a, d, rest, p):
    for x in reversed(rest):
        a = [value(a[i:i+d+1], x) % p for i in range(0, len(a), d+1)]
    return a


def sequence(M, p, rng):
    a = gram(M, p)
    out = []
    for _ in range(8):
        t = [rng.randrange(p) for i in range(5)]
        z = value(specialize(a, 4, t[1:], p), t[0]) % p
        assert z == determinant(direct(M, p, t), p)
    for k in range(5, 0, -1):
        d = 4 << (5-k)
        assert len(a) == (d+1)**k
        b = specialize(a, d, [0]*(k-1), p)
        f = [j*x % p for j, x in enumerate(b) if j]
        g = gcd(b[:], f, p)
        assert b[0] and b[-1] and g == [1]
        out.append(b[0])
        if k > 1:
            c = contract(a, d, k, p)
            for _ in range(4):
                t = [rng.randrange(p) for i in range(k-1)]
                f = specialize(a, d, t, p)
                result = value(specialize(c, 2*d, t[1:], p), t[0]) % p
                assert result == invariant(f, p)
                # Match the SL2 law for arbitrary invertible substitutions.
                while True:
                    w, x, y, z = [rng.randrange(p) for i in range(4)]
                    det = (w*z-x*y) % p
                    if det:
                        break
                u = substitute(f, w, x, y, z, p)
                assert invariant(u, p) == result*pow(det, d, p) % p
            a = c
    return out


def matrank(A, p):
    B = [list(x) for x in A]
    n = 0
    for j in range(len(B[0])):
        i = next((i for i in range(n, len(B)) if B[i][j] % p), None)
        if i is None:
            continue
        B[i], B[n] = B[n], B[i]
        v = pow(B[n][j], -1, p)
        for i in range(n+1, len(B)):
            t = B[i][j]*v % p
            B[i] = [(x-y*t) % p for x, y in zip(B[i], B[n])]
        n += 1
    return n


def good(M, p, t):
    U = ident(9)
    R = U[:5]
    R[0] = [(x+t*y) % p for x, y in zip(R[0], M[0])]
    A = [[0]*4 for _ in range(4)]
    for i, j in combinations(range(4), 2):
        a, b = i+5, j+5
        s = determinant(R+[U[a], M[a], U[b], M[b]], p)
        if not s:
            return None
        A[i][j] = A[j][i] = s
    d = determinant(A, p)
    if pow(d, (p-1)//2, p) != 1:
        return None
    # In each three-space the four bilinear forms span all two-forms.
    for i in range(5):
        V = R+[M[i]]
        wedge = [[determinant(V+[U[a], M[a], U[j]], p) for j in range(9)]
                 for a in range(5, 9)]
        if matrank(wedge, p) != 3:
            return None
    return d


def lower(M, p):
    for t in range(70):
        d = good(M, p, t)
        if d:
            return t, d
    raise RuntimeError(p)


def direct(M, p, t):
    U = ident(9)
    R = [[(x+u*y) % p for x, y in zip(row, v)] for u, row, v in zip(t, U, M)]
    return [[determinant(R+[U[i], M[i], U[j], M[j]], p) for i in range(5, 9)]
            for j in range(5, 9)]


def invariant(f, p):
    n = len(f)-1
    return sum((-1)**i*a*b*pow(comb(n, i), -1, p)
               for i, (a, b) in enumerate(zip(f, reversed(f)))) % p


def substitute(f, w, x, y, z, p):
    from etale import conv
    v = [0]*len(f)
    for i, b in enumerate(f):
        a = [b]
        for j in range(len(f)-1):
            a = conv(a, [y, z] if j < i else [w, x], p)
        for j, c in enumerate(a):
            v[j] = (v[j]+c) % p
    return v


def main():
    rng = Random(85413)
    table = []
    U = ident(9)
    tests = 0
    for p in PRIMES:
        M = full_matrix(json.loads((HERE/"local"/f"{p}.json").read_text()), 3)
        for b in (4, 5):
            for I in combinations(range(9), b):
                assert matrank([U[i] for i in I]+[M[i] for i in I], p) == min(9, 2*b)
                tests += 1
        table.append([p, *sequence(M, p, rng), *lower(M, p)])
        print("Invariant chain and square", *table[-1])
    text = (HERE.parent/"paper"/"largest.tex").read_text(encoding="utf8")
    data = text.split(r"\label{eq:invarsum}")[1].split(r"\hline")[1].split(r"\end{array}")[0]
    assert table == [list(map(int, re.findall(r"\d+", s))) for s in data.strip().splitlines()]
    print("Block sets", tests, "squarefree fibres", 35, "substitution tests", 112)


if __name__ == "__main__":
    main()
