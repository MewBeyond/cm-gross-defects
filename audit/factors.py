"""Subgroups of two alternating factors and simultaneous degree bounds.

Count subgroups of A5 x A5 by pairs of sections. Each pair contributes
the number of isomorphisms between its two quotients. Compare the
ordered batching criterion with independent searches on small lists.
"""
from collections import Counter
from itertools import combinations, product, permutations
from math import prod, factorial
from random import Random

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def alternating():
    group = [p for p in permutations(range(5))
             if sum(p[i] > p[j] for i, j in combinations(range(5), 2)) % 2 == 0]
    label = {g: i for i, g in enumerate(group)}
    assert len(group) == 60 and group[0] == tuple(range(5))
    return [[label[tuple(a[i] for i in b)] for b in group] for a in group]


def subgroup_list(T):
    def enlarge(gens):
        L = [0]
        seen = {0}
        for u in L:
            for g in gens:
                v = T[u][g]
                if v not in seen:
                    seen.add(v)
                    L.append(v)
        return frozenset(L)

    S = {frozenset([0]): ()}
    steps = list(S)
    for H in steps:
        for x in range(1, len(T)):
            if x in H:
                continue
            gens = S[H]+(x,)
            K = enlarge(gens)
            if K not in S:
                S[K] = gens
                steps.append(K)
    return S


def quotient(T, H, N):
    index, reps = {}, []
    for x in sorted(H):
        if x not in index:
            for y in N:
                index[T[x][y]] = len(reps)
            reps.append(x)
    assert len(index) == len(H) == len(N)*len(reps)
    if any(index[T[x][y]] != index[y] for x in N for y in H):
        return None
    return tuple(tuple(index[T[x][y]] for y in reps) for x in reps)


def isomorphisms(S, T):
    if len(S) == 1:
        return 1
    # A short generating list and its labelled right Cayley graph.
    expected = len(S)

    def generators():
        for d in [1, 2]:
            for gs in combinations(range(1, expected), d):
                reached = [0]
                for x in reached:
                    for y in gs:
                        if S[x][y] not in reached:
                            reached.append(S[x][y])
                if len(reached) == expected:
                    return reached, gs
        raise AssertionError("Need more than two generators")

    reach, gens = generators()

    def good(images):
        f, seen = {0: 0}, {0}
        for x in reach:
            for y, z in zip(gens, images, strict=True):
                u, v = S[x][y], T[f[x]][z]
                if u in f:
                    if f[u] != v:
                        return False
                elif v not in seen:
                    f[u] = v
                    seen.add(v)
                else:
                    return False
        assert len(seen) == expected
        return True

    return sum(good(v) for v in permutations(range(1, expected), len(gens)))


def goursat():
    T = alternating()
    subs = subgroup_list(T)
    assert Counter(map(len, subs)) == {1: 1, 2: 15, 3: 10, 4: 5, 5: 6, 6: 10, 10: 6, 12: 5, 60: 1}
    sections = Counter()
    for H in subs:
        for N in subs:
            if N <= H:
                Q = quotient(T, H, N)
                if Q:
                    sections[len(N), Q] += 1
    stats = Counter()
    aut = {}
    for (a, S), f in sections.items():
        for (b, U), g in sections.items():
            if len(S) != len(U):
                continue
            n = len(S)
            iso = isomorphisms(S, U)
            assert iso == aut.setdefault(n, iso) > 0
            # A coordinate is wholly contained just when its kernel has order 60.
            cost = 5**((a < 60)+(b < 60))
            order = a*b*n
            assert 3600 % order == 0 and 3600//order >= cost
            stats[cost, 3600//order] += iso*f*g
    assert aut == {1: 1, 2: 1, 3: 2, 4: 6, 5: 4, 6: 6, 10: 20, 12: 24, 60: 120}
    assert [stats[q, q] for q in (1, 5, 25)] == [1, 10, 25]
    print("Alternating subgroups", len(subs), "normal sections", sum(sections.values()),
          "subgroups on two factors", sum(stats.values()), "minimum indices", [1, 5, 25])


def assignments(costs, sizes):
    if not costs:
        return True
    for choice in product(range(len(sizes)), repeat=len(costs)):
        load = [1]*len(sizes)
        for i, tag in enumerate(choice):
            load[tag] *= costs[i]
        if all(x <= y for x, y in zip(load, sizes, strict=True)):
            return True
    return False


def packing(costs, sizes):
    if not sizes:
        return not costs
    if prod(costs) > prod(sizes):
        return False
    n = len(costs)
    for mask in range(1 << n):
        batch = [c for j, c in enumerate(costs) if mask >> j & 1]
        if prod(batch) <= sizes[0]:
            rest = [c for j, c in enumerate(costs) if not (mask >> j & 1)]
            if packing(rest, sizes[1:]):
                return True
    return False


def quintics(sizes):
    total = 0
    for n in sizes:
        while n >= 5:
            total += 1
            n //= 5
    return total


def batches():
    rng = Random(87311)
    sizes = (1, 4, 5, 6, 24, 25, 26, 124, 125, 126)
    checks = 0
    for n, k in product(range(4), range(6)):
        for ds in product(sizes, repeat=n):
            assert (quintics(ds) >= k) == assignments([5]*k, ds)
            checks += 1
    for _ in range(2000):
        costs = [rng.choice([5, 5, 14, 42, 462]) for _ in range(rng.randrange(7))]
        ds = [rng.choice([1, 4, 5, 14, 24, 25, 41, 42, 68, 70, 124, 125, 210, 461, 462,
                          2310, 4620, 19404]) for _ in range(rng.randrange(5))]
        assert packing(costs, ds) == assignments(costs, ds)
        checks += 1
    assert not packing([5, 14], [9, 9]) and 5*14 <= 9*9
    assert not packing([5, 5, 5], [12, 12]) and 5**3 <= 12**2
    for k in (1, 1048, 15226, 811615):
        assert quintics([5]*k) == k
        assert (5**k-1)//5 < 5**(k-1) == (5**k)//5
    for d in range(1, 6):
        assert len({p[:d] for p in permutations(range(5))}) == factorial(5)//factorial(5-d)
    print("Ordered batch tests", checks, "quintic budgets", [1048, 15226, 811615])


if __name__ == "__main__":
    goursat()
    batches()
