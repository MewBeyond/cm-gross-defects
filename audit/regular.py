"""Exhaustive finite-field test of the regular alternating action.

Use the twelve actual permutations. The rank test is performed on
the entire system modulo successive powers of the parameter, without
computing an inverse on any block or using a second order formula.
All projective points with zero coset sums over the field of order
five are covered via left and right translations.
"""
from collections import Counter
from itertools import combinations, permutations, product
from random import Random

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def compose(x, y):
    return tuple(x[i] for i in y)


E = tuple(range(4))
G = [g for g in permutations(E) if sum(g[i] > g[j] for i, j in combinations(E, 2)) % 2 == 0]
N = [g for g in G if compose(g, g) == E]
sigma = (1, 2, 0, 3)
blocks = [[compose(t, g) for g in N] for t in (E, sigma, compose(sigma, sigma))]
G = sum(blocks, [])
assert len(G) == len(set(G)) == 12
group = range(12)
inverse = [next(h for h in G if compose(g, h) == E) for g in G]
entry = [[G.index(compose(g, h)) for h in inverse] for g in G]
actions = {tuple(G.index(compose(g, compose(x, h))) for x in G) for g in G for h in G}
assert len(actions) == 144
characters = [[1 if i == j or i == 0 else -1 for i in range(4)] for j in range(1, 4)]


def normalized(x):
    y = pow(next(v for v in x if v), -1, 5)
    return bytes((v*y) % 5 for v in x)


def all_points():
    data = [v+((-sum(v)) % 5,) for v in product(range(5), repeat=3)]
    for a, b, c in product(data, repeat=3):
        u = a+b+c
        if next((v for v in u if v), 0) == 1:
            yield bytes(u)


def labels(x):
    S = []
    for j in range(0, 12, 4):
        a = x[j:j+4]
        assert sum(a) % 5 == 0
        if any(a):
            s = {i for i, y in enumerate(characters)
                 if sum(r*t for r, t in zip(a, y)) % 5}
            assert s
            S.append(s)
    h = len(S)
    edges = sum(bool(u & v) for u, v in combinations(S, 2))
    return h, max(h-edges, 1)


def nullity(A):
    rows = [list(v) for v in A]
    n = len(rows)
    r = 0
    for k in range(n):
        j = next((i for i in range(r, n) if rows[i][k] % 5), None)
        if j is None:
            continue
        rows[j], rows[r] = rows[r], rows[j]
        a = rows[r]
        c = pow(a[k], -1, 5)
        for b in rows[r+1:]:
            if b[k] % 5:
                t = b[k]*c % 5
                b[k:] = [(x-t*y) % 5 for x, y in zip(b[k:], a[k:])]
        r += 1
    return n-r


def check(x, rng):
    support = [i for i in group if x[i]]
    h, first = labels(x)
    n = len(support)
    zero = [0]*n

    def compressed(v):
        T = [[v[entry[i][j]] for j in support] for i in support]
        return [[(a*x[i]-(sum(t*x[k] for t, k in zip(row, support)) if i == j else 0)) % 5
                 for j, a in zip(support, row)] for i, row in zip(support, T)]

    for _ in range(100):
        A = compressed([rng.randrange(5) for _ in N]+[0]*8)
        if nullity(A) != h:
            continue
        C = compressed([0]*4+[rng.randrange(5) for _ in N]+[0]*4)
        L = [a+zero for a in A]+[c+a for c, a in zip(C, A)]
        if nullity(L) != h+first:
            continue
        M = [u+zero for u in L]+[zero+c+a for c, a in zip(C, A)]
        if nullity(M) == h+first+1:
            break
    else:
        raise AssertionError((x, h, first))
    for _ in range(50):
        T = [rng.randrange(5) for _ in group]
        if nullity(compressed(T)) == 1:
            return h, first
    raise AssertionError(x)


def verify():
    rng = Random(18431)
    seen = set()
    counts = Counter()
    orbits = Counter()
    for x in all_points():
        if x not in seen:
            orbit = {normalized([x[i] for i in a]) for a in actions}
            assert x in orbit and seen.isdisjoint(orbit)
            seen.update(orbit)
            key = check(x, rng)
            assert all(labels(y) == key for y in orbit)
            counts[key] += len(orbit)
            orbits[key] += 1
    assert len(seen) == (5**9-1)//4
    assert len(counts) == 6
    print("Zero coset sums in the regular action", sorted(counts.items()))
    print("Translation orbits and second order checks", sum(orbits.values()), sorted(orbits.items()))


if __name__ == "__main__":
    verify()
