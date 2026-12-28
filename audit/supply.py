"""Four-element supports. Check both roots together over each quadratic algebra."""
from itertools import combinations
from math import comb, factorial, prod
import json
import re

from deep import PRIMES, HERE, full_matrix, ident, inverse
from invariants import determinant, matrank
from octic import mul

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def total(A, B, p, k=1):
    return [[(a+k*b) % p for a, b in zip(x, y)] for x, y in zip(A, B)]


def block(A):
    """Expand an array with two by two matrix entries to an ordinary array."""
    return [[z for B in row for z in B[i]] for row in A for i in range(2)]


def count(M, p):
    good = []
    unit, nil = ident(2), [[0, 0], [0, 0]]

    def left(A, B):
        # Scalar times block matrix, with ordinary matrix contraction.
        return [[[[sum(a*b[c][i][j] for a, b in zip(r, B)) % p
                    for j in range(2)] for i in range(2)]
                 for c in range(len(B[0]))] for r in A]

    for I in combinations(range(9), 4):
        A = [[row[i] % p for i in I] for row in M]
        P = [[u, A[i]] for u, i in zip(ident(4), I)]
        gram = [[determinant(U+V, p) for V in P] for U in P]
        assert all(gram[i][j] for i, j in combinations(range(4), 2))
        d = determinant(gram, p)
        assert d
        # Independent two by two eigenline problem.
        K = inverse(P[0]+P[1], p, p)
        S = mul(P[2]+P[3], K, p)
        C, D = [r[:2] for r in S[:2]], [r[2:] for r in S[:2]]
        G, H = [r[:2] for r in S[2:]], [r[2:] for r in S[2:]]
        T = mul(mul(C, inverse(G, p, p), p), mul(H, inverse(D, p, p), p), p)
        tr = (T[0][0]+T[1][1]) % p
        delta = (tr*tr-4*determinant(T, p)) % p
        assert delta and pow(delta, (p-1)//2, p) == pow(d, (p-1)//2, p)
        if pow(d, (p-1)//2, p) == 1:
            good.append(I)

        # Represent the algebra by F_p[T]. At each root x of the
        # characteristic polynomial, v = (T+(x-tr)I)w spans an eigenline.
        w = next([[1], [b]] for b in range(3)
                 if determinant([[1, b], mul([[1, b]], list(zip(*T)), p)[0]], p))
        Z = total(T, unit, p, -tr)
        v = [[total([[0, 0], [0, 0]], unit, p, a[0])] for a in mul(Z, w, p)]
        v = [[total(r[0], T, p, b[0])] for r, b in zip(v, w)]
        assert left(T, v) == [[mul(T, y, p)] for y, in v]
        col = left(inverse(C, p, p), v) + left(inverse(D, p, p), v)
        X = left(K, [[y, nil] if i < 2 else [nil, y] for i, (y,) in enumerate(col)])
        assert matrank(block(X), p) == 4
        V = left(A, X)
        W = [X[I.index(i)] if i in I else V[i] for i in range(9)]
        assert all(matrank(block([r, s]), p) == 4 for r, s in combinations(W, 2))
        B = []
        for j, i in enumerate(I):
            # Find one generator that is nonzero at both roots.
            b = next(a for a in range(3) if determinant(total(*X[j], p, a), p))
            slope = mul(total(*V[i], p, b), inverse(total(*X[j], p, b), p, p), p)
            assert [mul(slope, y, p) for y in X[j]] == V[i]
            B.append([total(nil, unit, p, x) for x in M[i]])
            B[-1][i] = total(B[-1][i], slope, p, -1)
        # Wedge kernels at a general mark, at the four internal zeros
        # and at the five zeros of external rows. The marked line
        # lies in each kernel, hence total rank suffices for both roots.
        for a in [None]+list(range(9)):
            J = list(I)+([a] if a is not None and a not in I else [])
            U = [[r[j] for j in J] for i, r in zip(I, B) if i != a]
            assert matrank(block(U), p) == 2*(len(J)-2)
    return good


def audit():
    source = (HERE.parent/"paper"/"supply.tex").read_text(encoding="utf8")
    table = source.split(r"\label{eq:supplycounts}")[1].split(r"\end{array}")[0]
    data = list(map(int, re.findall(r"\d{2,}", table)))
    assert data[:7] == list(PRIMES) and len(data) == 14
    n = 0
    for p, b in zip(PRIMES, data[7:]):
        R = full_matrix(json.loads((HERE/"local"/f"{p}.json").read_text()), 3)
        sets = count(R, p)
        assert len(sets) == b
        n += 2*b
        print("Four positions", p, b, "first", tuple(i+1 for i in sets[0]))
    all_sets = len(PRIMES)*comb(9, 4)
    assert (all_sets, n) == (882, 892)
    assert factorial(9)*2 == 42*factorial(3)*factorial(4)*factorial(5)
    assert 42*41*40 == 68880
    for b in (40, 41, 42):
        assert factorial(b-1) < factorial(b)//2
    # An observed prime may supply one, two or three of the 42 labels.
    # Check the simultaneous degree formula after any available prefix.
    for j in range(3):
        for m in range(1, 4-j):
            degree = factorial(42-j)//factorial(42-j-m)
            assert degree == prod(range(43-j-m, 43-j))
    print("Principal tests", all_sets, "rational lines", n,
          "geometric lines", 2*all_sets, "deleted marks", 18*all_sets)


if __name__ == "__main__":
    audit()
