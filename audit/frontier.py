"""Exact integer checks for the rectangular construction in the paper.

The linear constraints and the cancellation of the linear term are tested on
every matrix unit of each small shape. The quadratic formula is also evaluated
at dense integer inputs with no reduction, division or rounding.
"""
from itertools import product
from random import Random

from geometry import basis, rank

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def add(x, y, c=1):
    return tuple(a+c*b for a, b in zip(x, y, strict=True))


def mul(x, y):
    cols = tuple(zip(*y, strict=True))
    return [tuple(sum(a*b for a, b in zip(row, col, strict=True)) for col in cols)
            for row in x]


def design(k, z, a, b, rng):
    q = k*(k+z)
    s = q+a+b
    m = s+z
    eye = basis(s)
    # Pick a random labelling on the ungrouped positions as well.
    label = [i % k if i < q else rng.randrange(k) for i in range(s)]
    U = [basis(k)[i] for i in label]
    cuts = [i for i in range(q) if i % k] + list(range(s, m))
    rng.shuffle(cuts)
    dest = dict(zip(range(k, q), cuts, strict=True))
    dest.update((i, i) for i in range(q, s))
    N = [(0,)*s for _ in range(m)]
    for i, j in dest.items():
        N[j] = add(eye[i], eye[label[i]], -1)
    for j in range(0, q, k):
        for i in range(1, k):
            N[j] = add(N[j], N[j+i], -1)
    assert mul(N, U) == [(0,)*k]*m
    assert all(rank(N, s, p) == s-k for p in (2, 3, 101))

    def check(D, dense):
        W = mul(D, U)
        L = [sum(W[r][i] for r in range(j, j+k))
             for j in range(0, q, k) for i in range(k)]
        L += [0]*a + [sum(W[i]) for i in range(q+a, s)]
        T = [add(D[i], eye[i], -L[i]) if i < s else D[i] for i in range(m)]
        V = mul(T, U)
        H = [(0,)*k for _ in range(s)]
        for c, r in dest.items():
            H[c] = tuple(-x for x in V[r])
        assert all(x == (0,)*k for x in H[:k])
        assert all(sum(x) == 0 for x in H[q+a:])
        assert mul(N, H) == [tuple(-t for t in row) for row in V]
        if not dense:
            return
        Y = [add(u, h) for u, h in zip(U, H, strict=True)]
        v = [sum(y) for y in Y]
        assert v[:k] == [1]*k and v[q+a:] == [1]*b and not any(L[q:q+a])
        assert q+b == s-a and q-k+a == s-k-b
        assert s+q-k == (q+b)+(q-k+a)
        THP = mul(mul(T, H), eye[:k])
        M = [add(add(N[i], D[i]), THP[i], -1) for i in range(m)]
        test = mul(M, Y)
        assert test == [tuple(L[i]*c for c in Y[i]) for i in range(s)]+[(0,)*k]*z
        # Rational support and exact kernel rank at one specialization suffice
        # to check that the relevant polynomial conditions are nonempty.
        assert all(sum(y) % 5 == 1 for y in Y)
        A = [add(M[i], eye[i], -L[i]) if i < s else M[i] for i in range(m)]
        assert rank(A, s, 5) == s-k
        assert rank(Y, k, 5) == k

    count = 0
    if k <= 3 and z <= 2 and a+b <= 2:
        for i, j in product(range(m), range(s)):
            D = [(0,)*s for _ in range(m)]
            D[i] = eye[j]
            check(D, False)
            count += 1
    for _ in range(2):
        D = [tuple(5*rng.randint(-20, 20) for _ in range(s)) for _ in range(m)]
        check(D, True)
    return count


def even_signs():
    count = 0
    for d in (2, 4, 6, 8):
        signs = [v for v in product((-1, 1), repeat=d) if v.count(-1) % 2 == 0]
        for i in range(d):
            assert sum(v[i] for v in signs) == 0
            for j in range(d):
                w = sum(v[i]*v[j] for v in signs)
                assert w == len(signs)*(i == j or d == 2)
                count += 1
    print("Even sign character pairings", count, "including the failure in degree two")


def main():
    rng = Random(98119)
    shapes = units = 0
    for k, z, n in product(range(1, 6), range(4), range(4)):
        for a in range(n+1):
            units += design(k, z, a, n-a, rng)
            shapes += 1
    print("Rectangular designs", shapes, "matrix units", units, "dense evaluations", shapes*2)
    even_signs()


if __name__ == "__main__":
    main()
