"""Optimize orders with bounded torsion and test the real-place correction."""
from collections import Counter
from itertools import product
from random import Random

from detection import coin, dot, literal_group, matrices

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def axes(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def projective(p, d, r, counts):
    orders = [0]*d+[1, 1]
    finite = [[(0,)*d+v] for v in [(1, a) for a in range(p)]+[(0, 1)]]
    free = [[v] for v in axes(d+2)[:d]]
    # Include a case missing one line. Only in this case can all lines be seen.
    for missing in (0, 1):
        places = free+finite[missing:]
        offsets = []
        for (chi,) in matrices(p, r, orders, 1):
            b = coin(p, r, orders, places, chi, 0)
            if d == 1 and p <= 3 and r == 2:
                assert b == literal_group(p, r, orders, places, chi, 0)
                counts["literal"] += 1
            invisible = sum(dot(chi, v[0]) % p**r == 0 for v in finite[missing:])
            assert sum(b) <= (d-1)*r+max(0, 2-invisible)
            offsets.append(sum(b)-(d-1)*r)
            counts["projective"] += 1
        assert max(offsets) == 1+missing


def stabilized(p, c, orders, finite, arch, counts):
    # Enumerate *all* primitive homomorphisms here, including unit multiples.
    # Compute the reduced finite group by literal intersection and addition.
    tau = max(orders)
    u_solutions, m = {}, p**c
    d = orders.count(0)
    mx = 0
    for u in product(*[range(1 if a else m) for a in orders]):
        if not any(x % p for x in u):
            continue
        for mask in product((0, 1), repeat=len(arch)):
            groups = finite+[g for g, bit in zip(arch, mask) if not bit]
            b = literal_group(p, c, orders, groups, u, 0)
            u_solutions[u, mask] = b
            counts["reduced"] += 1
            if all(mask):
                mx = max(mx, sum(b))
    distributions = []
    for r in (c+tau, c+tau+1):
        q = p**r
        sizes, pairs = Counter(), Counter()
        choices = [range(0, q, p**(r-a) if a else 1) for a in orders]
        for chi in product(*choices):
            if not any(x % p for x in chi):
                continue
            u = tuple(x % m for x in chi)
            theta = tuple(x//p**(r-a) for a, x in zip(orders, chi) if a)
            mask = tuple(int(bool(dot(chi, g[0]) % q)) for g in arch)
            pairs[u, theta] += 1
            expected = u_solutions[u, mask]
            b = coin(p, r, orders, finite+arch, chi, c)
            assert b == expected, (p, c, orders, finite, arch, r, chi, b, expected)
            sizes[b] += 1
            counts["primitive"] += 1
        assert max(map(sum, sizes)) == mx
        assert set(pairs.values()) == {p**((r-c)*d)}
        assert len(pairs) == (m**d-(m//p)**d)*p**sum(orders)
        distributions.append(sizes)
    assert distributions[1] == Counter({b: a*p**d for b, a in distributions[0].items()})


def finite_index(counts):
    rng = Random(362915)
    for p, c in product((2, 3), (1, 2)):
        for d, tails in ((1, []), (1, [1]), (1, [2]), (1, [1, 1]), (2, []),
                         (2, [1]), (2, [2])):
            if p == 3 and d == c == 2 and tails:
                continue
            orders = [0]*d+tails
            n = len(orders)
            e = axes(n)
            # Real involutions are on separate torsion axes. This gives a
            # simultaneous detecting character, as in the number field case.
            arch = [] if p > 2 else [[tuple(x*2**(a-1) for x in row)]
                                      for a, row in zip(tails, e[d:])]
            fixed = [tuple(x*p**c for x in row) for row in e]
            for trial in range(3):
                finite = [fixed+[tuple(rng.randrange(p**c) for _ in range(n))
                                 for _ in range(trial)] for _ in range(1+trial % 2)]
                stabilized(p, c, orders, finite, arch, counts)
                counts["systems"] += 1


def seven(counts):
    # In A/D both real images agree and generate. The group here is the
    # minimal model of those data, not a computation of the full A.
    assert 3**2-7 == 2 and 4 < 28//4 < 9
    orders = [0, 1]
    places = [[(1, 0)], [(0, 1)], [(0, 1)]]
    for r in range(1, 25):
        for t in (0, 1):
            chi = (1, t*2**(r-1))
            assert coin(2, r, orders, places, chi, 0) == (1,)*t
            counts["twists"] += 1


def main():
    counts = Counter()
    for p in (2, 3, 5):
        for d in (1, 2, 3):
            for r in (2, 3):
                if d == 3 and (p == 5 or (p == 3 and r == 3)):
                    continue
                projective(p, d, r, counts)
    finite_index(counts)
    seven(counts)
    print("Order maxima", *[k+"="+str(v) for k, v in sorted(counts.items())])


if __name__ == "__main__":
    main()
