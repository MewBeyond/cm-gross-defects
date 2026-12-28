"""Local spans for every splitting type in small dimensions and signed
Frobenius actions. The local models retain every possible plus coefficient
in the split blocks, before imposing global unit conditions.
"""
from collections import Counter
from itertools import permutations, product
from math import comb, factorial
from random import Random

from etale import Quotient, conv
from geometry import basis, dot, proj, rank

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def signed_cycles(perm, signs):
    left = set(range(len(perm)))
    out = []
    while left:
        i = min(left)
        sign, size = 1, 0
        while i in left:
            left.remove(i)
            sign *= signs[i]
            i = perm[i]
            size += 1
        out.append(sign*size)
    return tuple(sorted(out))


def negative(perm, signs):
    cycles = signed_cycles(perm, signs)
    h = sum(x < 0 for x in cycles)
    n = len(perm)
    full = tuple(perm[i]+n*((signs[i] < 0) ^ b) for b in (0, 1) for i in range(n))
    assert h == 2*len(cycles)-len(signed_cycles(full, (1,)*(2*n)))
    return h


def times(a, b):
    return [[sum(x*y for x, y in zip(r, c)) for c in zip(*b)] for r in a]


def parse(A):
    p, sg = [], []
    for v in zip(*A):
        i, = (j for j, x in enumerate(v) if x)
        assert abs(v[i]) == 2
        p.append(i)
        sg.append(v[i]//2)
    assert sorted(p) == list(range(4))
    return p, sg


def actions():
    C = [[1, 1, 0, 0], [1, -1, 0, 0], [0, 0, 1, 1], [0, 0, 1, -1]]
    S = [[0, -1, -1, 1], [1, 0, -1, -1], [1, 1, 0, 1], [-1, 1, -1, 0]]
    joint, twins, reps = Counter(), Counter(), Counter()
    for p in permutations(range(4)):
        parity = (-1)**sum(a > b for i, a in enumerate(p) for b in p[i+1:])
        for sg in product([-1, 1], repeat=4):
            A = [[sg[j]*int(i == p[j]) for j in range(4)] for i in range(4)]
            h = negative(p, sg)
            if p[0]//2 == p[1]//2:
                B = times(times(C, A), C)
                joint[h, negative(*parse(B))] += 1
            W = [[parity*x for x in r] for r in A]
            if times(A, S) == times(S, W):
                assert negative(p, [x*parity for x in sg]) == h
                twins[h] += 1
                reps[p] += 1
    assert len(reps) == 24 and set(reps.values()) == {2}
    assert [twins[i] for i in range(5)] == [9, 24, 14, 0, 1]
    assert [[joint[i, j] for j in range(5)] for i in range(5)] == [
        [9, 20, 4, 0, 0], [20, 28, 8, 0, 0], [4, 8, 14, 4, 0],
        [0, 0, 4, 4, 0], [0, 0, 0, 0, 1]]
    assert sum(t for (i, j), t in joint.items() if max(1, i) != max(1, j)) == 32
    assert sum(t for (i, j), t in joint.items() if (i > 1) != (j > 1)) == 24

    dist = Counter()
    for k in range(9):
        p = [(j+k) % 9 for j in range(9)]
        dist.update(negative(p, sg) for sg in product([-1, 1], repeat=9))
    assert sum(dist.values()) == 4608
    assert all(dist[i] == comb(9, i)+128*comb(3, i)+1536*comb(1, i) for i in range(10))
    poly = [1]
    for n in range(1, 7):
        poly = conv(poly, [2*n-1, 1])
        freq = Counter(negative(p, sg) for p in permutations(range(n))
                       for sg in product([-1, 1], repeat=n))
        assert sum(freq.values()) == (2**n)*factorial(n)
        assert [freq[i] for i in range(n+1)] == poly
    fs = ([11, -31, 27, -9, 1], [29, -94, 87, -18, 1])
    for i, p in enumerate([19, 59]):
        for j, f in enumerate(fs):
            g = [(-1)**(a//2)*f[a//2] if not a % 2 else 0 for a in range(9)]
            degrees = tuple(Quotient(p, [x % p for x in v]).cycle_type() for v in (f, g))
            assert degrees == (([1, 1, 2], [1, 1, 2, 4]) if i == j else ([2, 2], [2, 2, 4]))
    print("Negative cycles: actions of orders 128, 48, 4608 and full signs through six pairs")
    print("Joint mismatches 32 of 128, positivity mismatches 24 of 128, factors at 19 and 59")


def spans(A, x, p):
    """Pull back a span directly, including the zero span."""
    local = [dot(r, x, p) for r in A]
    if not any(local):
        return A
    a = next(i for i, t in enumerate(local) if t)
    return [[(local[a]*u-t*v) % p for u, v in zip(row, A[a])]
            for t, row in zip(local, A)]


def direct(blocks, R, B, x, p):
    d = len(x)
    e = sum(map(len, blocks[:len(R)]))
    ambient = d+e
    ids = basis(ambient)
    rows = []
    for i, J in enumerate(blocks):
        if i >= len(R):
            rows.extend(spans([ids[j] for j in J], x+[0]*e, p))
            continue
        for sign in (-1, 1):
            A = [[a+sign*b for a, b in zip(ids[j], ids[d+j])] for j in J]
            A.append(R[i]+[sign*a for a in B[i]])
            rows.extend(spans(A, x+[0]*e, p))
    return ambient-rank(rows, ambient, p)


def coefficients(blocks, R, B, x, p):
    D = set(range(len(R)))
    I = [i for i, J in enumerate(blocks) if any(x[j] for j in J)]
    T = sorted(D.intersection(I))
    Z = sorted(i for i in D.difference(T) if not dot(R[i], x, p))

    def mat(Y, pos):
        return [[(sum(Y[i][u]*x[u] for u in blocks[j])
                  - (i == j)*dot(R[i], x, p)) % p for j in pos] for i in T+Z]
    minus = len(I)-rank(mat(R, I), len(I), p)
    plus = len(T)-rank(mat(B, T), len(T), p)
    assert minus >= max(1, len(I)-len(T)-len(Z))
    if not R:
        assert minus == len(I) and plus == 0
    return minus+plus, len(Z)


def star(blocks, R, B, mask, p):
    g = len(R)
    I = sorted(mask)
    T = [i for i in I if i < g]
    pivot = I[-1]
    keep = [i for i in T if i != pivot]
    allowed = list(blocks[pivot])
    for u in proj(len(allowed), p):
        x = [0]*sum(map(len, blocks))
        for j, a in zip(allowed, u):
            x[j] = a
        if any(not dot(row, x, p) for row in R):
            continue
        if pivot < g and dot(R[pivot], x, p) == dot(B[pivot], x, p):
            continue
        for Y, L in [(R, keep), (B, T)]:
            M = [[(sum(Y[i][a]*x[a] for a in blocks[j])
                   - (i == j)*dot(R[i], x, p)) % p for j in L] for i in L]
            assert rank(M, len(L), p) == len(L)
        assert len(I)-len(keep) == max(1, len(I)-len(T))
        return
    raise AssertionError("no pivot in the search field")


def models():
    rng = Random(852217)
    cases = supports = silent = 0
    for degrees in product((1, 2), repeat=3):
        blocks = [range(sum(degrees[:i]), sum(degrees[:i+1])) for i in range(3)]
        d = sum(degrees)
        for g in range(4):
            for p in (3, 5):
                R = [[rng.randrange(1, p) for _ in range(d)] for _ in range(g)]
                B = [[rng.randrange(p) for _ in range(sum(degrees[:g]))] for _ in range(g)]
                for i in range(g):
                    j = blocks[i][0]
                    B[i][j] = (R[i][j]+1) % p
                if p == 5:
                    for marks in product((0, 1), repeat=3):
                        if any(marks):
                            star(blocks, R, B, [i for i, t in enumerate(marks) if t], p)
                            supports += 1
                for line in proj(d, p):
                    x = list(line)
                    dim, z = coefficients(blocks, R, B, x, p)
                    assert direct(blocks, R, B, x, p) == dim
                    cases += 1
                    silent += z > 0
    print("All projective points in", cases, "block tests including", silent,
          "with silent rows and", supports, "minor witnesses")


if __name__ == "__main__":
    actions()
    models()
