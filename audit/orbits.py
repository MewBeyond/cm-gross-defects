"""Exact finite checks of the group algebra and subfield calculations.

One side works with functions on the whole group and adds indicator
functions of right-translation orbits. The other side works in dimension
d and uses the fixed spaces. The two rank calculations use integers.
"""
from itertools import combinations, permutations, product
from math import gcd

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def rank(rows):
    # Sparse, primitive integer elimination. Each step preserves rational span.
    basis = {}
    for row in rows:
        v = {i: a for i, a in enumerate(row) if a}
        while v:
            j = min(v)
            if j not in basis:
                basis[j] = v
                break
            old = basis[j]
            a, b = old[j], v[j]
            if a != 1:
                v = {i: c*a for i, c in v.items()}
            for i, c in old.items():
                w = v.get(i, 0)-b*c
                if w:
                    v[i] = w
                else:
                    v.pop(i, None)
            h = gcd(*v.values())
            if h > 1:
                v = {i: c//h for i, c in v.items()}
    return len(basis)


def composition(g, h):
    return tuple(g[abs(i)-1] * (1 if i > 0 else -1) for i in h)


def neg(x):
    return tuple(-i for i in x)


def matrix(g):
    return [[int(t == i)-int(t == -i) for t in g] for i in range(1, len(g)+1)]


def add(rows):
    return tuple(map(sum, zip(*rows)))


def full(d):
    return sorted(tuple(a*b for a, b in zip(p, s)) for p in permutations(range(1, d+1))
                  for s in product([1, -1], repeat=d))


def generated(mul, start, gen):
    out = set(start)
    pending = list(start)
    while pending:
        i = pending.pop()
        for j in gen:
            k = mul[i][j]
            if k not in out:
                out.add(k)
                pending.append(k)
    return frozenset(out)


def subgroups(mul, e):
    subs = {frozenset([e])}
    pending = list(subs)
    while pending:
        H = pending.pop()
        for g in set(range(len(mul)))-H:
            J = generated(mul, H, H | {g})
            if J not in subs:
                subs.add(J)
                pending.append(J)
    return sorted(subs, key=lambda x: (len(x), sorted(x)))


def columns(G, H):
    """Columns of the averaging operator, omitting a scalar denominator."""
    total = [add([r for r in rows]) for rows in zip(*(matrix(G[h]) for h in H))]
    return list(zip(*total))


def indicators(mul, H):
    sets = {frozenset(row[h] for h in H) for row in mul}
    assert len(sets)*len(H) == len(mul)
    return [tuple(int(i in c) for i in range(len(mul))) for c in sorted(sets, key=min)]


def check_group(G, D, jump):
    d = len(G[0])
    e = G.index(tuple(range(1, d+1)))
    assert neg(G[e]) in G
    mul = [[G.index(composition(g, h)) for h in G] for g in G]
    C = list(zip(*[sum(matrix(g), []) for g in G]))
    assert rank(C) == D
    H = subgroups(mul, e)
    functions = [indicators(mul, h) for h in H]
    averages = [columns(G, h) for h in H]

    def check(ids):
        B = sorted(set(v for i in ids for v in functions[i]))
        known = rank(B)+D-rank(B+C)
        V = [v for i in ids for v in averages[i] if any(v)]
        # All independent entries measured by norm logarithms, evaluated
        # on the spanning list of signed group elements.
        W = [tuple(sum(a*b for a, b in zip(v, matrix(g)[r])) for g in G)
             for v in V for r in range(d)]
        assert rank(W) == known
        if D == d*d:
            assert rank(V)*d == known
        return known

    for i in range(len(H)):
        check([i])
    steps = {}
    last = 0
    for m in sorted(set(map(len, functions))):
        n = check([i for i, f in enumerate(functions) if len(f) <= m])
        if n != last:
            steps[m] = n
        last = n
    assert steps == jump
    if len(G) == 48 and d == 3:
        e1, e2, e12 = (1, 0, 0), (0, 1, 0), (1, 1, 0)

        def fixed(x):
            return H.index({i for i, g in enumerate(G) if
                            all(sum(a*b for a, b in zip(r, x)) == c
                                for r, c in zip(matrix(g), x))})
        i, j, k = map(fixed, (e1, e2, e12))
        assert check([i, j, k]) == check([i, j]) == 6
        c = H.index({e, G.index(neg(G[e]))})
        even = H.index({i for i, g in enumerate(G) if tuple(map(abs, g)) == G[e]
                        and sum(t < 0 for t in g) % 2 == 0})
        assert H[even] & H[c] == {e} and check([c, even]) == 0
        # No normality restriction. Exhaust every unordered subgroup pair.
        for i, j in combinations(range(len(H)), 2):
            check([i, j])
        print("Signed cubic group, unordered pairs", len(H)*(len(H)-1)//2)
    return len(H)


def fourier(n):
    # Reduce each determinant modulo X**n-1. At prime order, vanishing
    # at a primitive root is equivalent to a constant coefficient list.
    count = 0
    for k in range(1, n+1):
        terms = [(p, (-1)**sum(a > b for a, b in combinations(p, 2)))
                 for p in permutations(range(k))]
        for r in combinations(range(n), k):
            for c in combinations(range(n), k):
                out = [0]*n
                for p, sign in terms:
                    out[sum(r[i]*c[p[i]] for i in range(k)) % n] += sign
                assert len(set(out)) > 1
                count += 1
    return count


def low_rank(group):
    # The permutation representation of S3 with global signs has
    # the constant line and a two-dimensional simple summand.
    G = [sum(matrix(g), []) for g in group]
    assert rank(G) == 5
    count = 0
    for x in product(range(-2, 3), repeat=3):
        if not any(x):
            continue
        a, b = ((1, 1, 1), (1, 1, 1)) if sum(x) else ((1, 1, -2), x)
        T = [[i*j for j in b] for i in a]
        assert rank(G+[sum(T, [])]) == 5 and rank(T) == 1
        y = [sum(i*j for i, j in zip(r, x)) for r in T]
        assert all(y)
        L = [[x[i]*T[i][j]-(i == j)*y[i] for j in range(3)] for i in range(3)]
        assert rank(L) == 2
        assert rank([[L[i][j]-x[i]*T[i][j] for j in range(3)] for i in range(3)]) == 3
        count += 1
    return count


def main():
    count = [check_group(full(d), d*d, {2*d: d*d}) for d in range(1, 4)]
    S = [g for g in full(3) if all(i > 0 for i in g) or all(i < 0 for i in g)]
    C = [g for g in S if tuple(map(abs, g)) in [(1, 2, 3), (2, 3, 1), (3, 1, 2)]]
    count.append(check_group(S, 5, {2: 1, 6: 5}))
    count.append(check_group(C, 3, {2: 1, 6: 3}))
    # Q8 acting on 1,i,j,k by left multiplication. The two-dimensional
    # representation occurs twice. It accounts for four parameters.
    half = [(1, 2, 3, 4), (2, -1, 4, -3), (3, -4, -1, 2), (4, 3, -2, -1)]
    count.append(check_group(half+list(map(neg, half)), 4, {8: 4}))
    print("Subgroup counts for six signed actions", count)
    print("Rank-one witnesses with zeros allowed in the direction", low_rank(S))
    print("Nonzero Fourier minors at prime orders 2, 3, 5 and 7",
          [fourier(n) for n in [2, 3, 5, 7]])
    # At order four the submatrix with rows and columns 0 and 2 is constant.
    assert len({i*j % 4 for i in (0, 2) for j in (0, 2)}) == 1


if __name__ == "__main__":
    main()
