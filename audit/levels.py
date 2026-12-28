"""Incidence for higher levels. Finite-field tests distinguish three objects:
exact local spans, arbitrary choices of lines at zero, and thin subspaces.
Topology enters only in the proof in the paper.
"""
from itertools import product, combinations
from random import Random
from geometry import basis, image, ker, proj, rank, size, dot

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def subspaces(n, p):
    """All nonzero subspaces, using echelon bases and sets of points."""
    points = list(proj(n, p))
    record = []
    for k in range(1, n+1):
        for piv in combinations(range(n), k):
            free = [(i, j) for i in range(k) for j in range(n) if j > piv[i] and j not in piv]
            for a in product(range(p), repeat=len(free)):
                u = [[int(j == r) for j in range(n)] for r in piv]
                for (i, j), v in zip(free, a):
                    u[i][j] = v
                dual = ker(u, n, p)
                mask = [j for j, x in enumerate(points) if all(not dot(t, x, p) for t in dual)]
                assert len(mask)*(p-1)+1 == p**k
                record.append((u, mask))
    assert len(record) == len({tuple(m) for _, m in record})
    return points, record


def largest_plane(n, p, pairs, points, record):
    out = [0] * len(points)
    for u, mask in record:
        if all(rank([image(pair, x, p) for x in u], 2, p) <= 1 for pair in pairs):
            for j in mask:
                out[j] = max(out[j], len(u))
    return out


def local_choices(n, p, pairs, points):
    out = [0] * len(points)
    for w in product(proj(2, p), repeat=len(pairs)):
        rows = [[(a*y-b*x) % p for x, y in zip(*pair)] for (a, b), pair in zip(w, pairs)]
        k = n - rank(rows, n, p)
        if k:
            for j, v in enumerate(points):
                if out[j] < k and all(not dot(row, v, p) for row in rows):
                    out[j] = k
    return out


def test():
    rng = Random(1387403)
    count = strict = higher = 0
    for n, p, length, trials in [(3, 2, 3, 60), (4, 2, 3, 30), (5, 2, 4, 22),
                                 (4, 3, 3, 30), (4, 5, 3, 12)]:
        points, record = subspaces(n, p)
        e = basis(n)
        for t in range(trials):
            pairs = [tuple(rng.choices(points, k=2)) for _ in range(length)]
            if t == 0:
                pairs = [(v, (0,)*n) for v in e]
            if t == 1 and n == 4:
                pairs = [(e[0], e[1]), (e[2], e[3])]
            levels = largest_plane(n, p, pairs, points, record)
            assert levels == local_choices(n, p, pairs, points)
            for x, k in zip(points, levels):
                exact, wedge = size(pairs, x, p), size(pairs, x, p, False)
                assert 1 <= exact <= k <= wedge
                assert (k >= 2) == (wedge >= 2)
                count += 1
                strict += int(k < wedge)
                higher += int(k >= 3)
    # Failure of the naive higher-minor criterion, including in characteristic zero.
    # x=e_1 lies in a wedge kernel of dimension three. The second pair has
    # rank two there. A thin space can take at most one of those two dimensions.
    e = basis(4)
    pairs = [(e[0], e[1]), (e[2], e[3])]
    for p in (2, 3, 5):
        assert size(pairs, e[0], p, False) == 3
        assert local_choices(4, p, pairs, [e[0]]) == [2]
    assert higher and strict
    print("Higher incidences", count, "of dimension at least three", higher,
          "strict wedge overestimates", strict)


if __name__ == "__main__":
    test()
