"""Cyclic detection, local norm obstructions and stable elementary divisors.

All examples use specified subgroups of finite-rank abelian pro-p groups.
They test algebraic identities, with no assertion of arithmetic realization.
"""
from itertools import combinations, product
from math import comb
from random import Random

from layers import factors, valuation
from octic import det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def dot(a, b):
    return sum(x*y for x, y in zip(a, b))


def matrices(p, r, orders, t):
    """Surjections to t factors of exponent p^r, up to change of basis."""
    n = len(orders)
    q = p**r
    for pivots in combinations(range(n), t):
        if any(orders[j] and orders[j] < r for j in pivots):
            continue
        # Reduced pivot columns in the residue field determine the chart.
        basis = [[int(i == j) for j in pivots] for i in range(n)]
        rest = [(i, j) for i in range(n) if i not in pivots for j in range(t)]
        choices = []
        for i, j in rest:
            h = max(int(i < pivots[j]), r-orders[i] if orders[i] else 0)
            choices.append(range(0, q, p**h))
        for values in product(*choices):
            for (i, j), v in zip(rest, values):
                basis[i][j] = v
            yield tuple(zip(*basis))


def torsion(p, orders):
    return [tuple(p**h if i == j else 0 for i in range(len(orders)))
            for j, h in enumerate(orders) if h]


def kernels(gens, chi, p, r):
    q = p**r
    z = [dot(chi, x) % q for x in gens]
    d, i = min((valuation(x, p, r), i) for i, x in enumerate(z))
    if d == r:
        return gens
    h = p**d
    u = pow(z[i]//h, -1, q//h)
    rows = [[(q//h)*x for x in gens[i]]]
    for j, g in enumerate(gens):
        if j != i:
            c = z[j]//h*u % (q//h)
            rows.append([a-c*b for a, b in zip(g, gens[i])])
    return rows


def coin(p, r, orders, places, chi, C):
    """Write all relations in a basis for the inverse image of the kernel."""
    q = p**r
    k = next(i for i, a in enumerate(chi) if a % p)
    v = pow(chi[k], -1, q)
    c = [(v*a) % q for a in chi]
    rel = torsion(p, orders)
    for g in places:
        rel.extend(kernels(g, chi, p, r))
    rows = []
    for a in rel:
        y = list(a)
        assert dot(a, c) % q == 0
        y[k] = dot(a, c)//q
        rows.append(y)
    exponents = factors(rows, p, r+C+1)
    assert not exponents or exponents[-1] <= r+C
    return tuple(reversed(exponents))


def literal_group(p, r, orders, places, chi, C):
    """No elimination. Enumerate the sets J, N and p^i J + N."""
    mods = [p**min(h or r+C, r+C) for h in orders]
    q = p**r
    zero = (0,)*len(mods)

    def add(a, b):
        return tuple((x+y) % d for x, y, d in zip(a, b, mods))

    def span(gens):
        out = {zero}
        for g in gens:
            orbit = {zero}
            x = add(zero, g)
            while x != zero:
                orbit.add(x)
                x = add(x, g)
            out = {add(x, y) for x in out for y in orbit}
        return out

    J = {x for x in product(*map(range, mods)) if dot(x, chi) % q == 0}
    N = {zero}
    for g in places:
        N = {add(x, y) for x in N for y in (J & span(g))}
    assert N <= J
    values = []
    U = J
    while len(U) > len(N):
        V = {tuple(p*y % d for y, d in zip(x, mods)) for x in U}
        V = {add(x, y) for x in V for y in N}
        i = 0
        while p**i * len(V) < len(U):
            i += 1
        assert p**i * len(V) == len(U) and i > 0
        values.append(i)
        U = V
    return tuple(sum(h > j for h in values) for j in range(values[0] if values else 0))


def cyclic(p, r, gens):
    q = p**r
    # An element of largest order must generate a cyclic image.
    v = min(gens, key=lambda x: min(valuation(y, p, r) for y in x))
    line = {tuple(i*y % q for y in v) for i in range(q)}
    return all(tuple(y % q for y in x) in line for x in gens)


def compare(p, cutoff, orders, places, counts):
    n = len(orders)
    L = 0
    while p**(L+1) <= len(places):
        L += 1
    general = torsion(p, orders) + sum(places, [])
    C = max(factors(general, p, 15), default=0)
    assert C < 15
    counts["C"] += int(C > 0)
    counts["L"] += int(L > 0)
    local, maxima, last = {}, {}, {}
    for r in range(1, cutoff+1):
        best = [0]*n
        current = {}
        for j, (chi,) in enumerate(matrices(p, r, orders, 1)):
            ans = coin(p, r, orders, places, chi, C)
            counts["cyclic"] += 1
            if any(v % (p**r) for v, h in zip(chi, orders) if h):
                counts["nonlift"] += 1
            if (r+C)*n <= (8 if p == 2 else 5) and j < 16:
                assert literal_group(p, r, orders, places, chi, C) == ans
                counts["literal"] += 1
            exps = ans + (0,)*(n-len(ans))
            current[chi] = exps
            best = list(map(max, best, exps))
            if r > 1:
                parent = last[tuple(x % (p**(r-1)) for x in chi)]
                assert all(b <= a+1 for a, b in zip(parent, exps))
                counts["parents"] += 1
        last = current
        maxima[r] = best
        assert best[0] <= r+C
        if r > 1:
            assert all(a <= b+1 for a, b in zip(best, maxima[r-1]))
        for t in range(2, n+2):
            c = comb(t, 2)
            local[r, t] = False
            for mat in matrices(p, r, orders, t):
                counts["higher"] += 1
                images = [[tuple(dot(x, y) for x in mat) for y in g] for g in places]
                is_cyc = all(cyclic(p, r, h) for h in images)
                local[r, t] |= is_cyc
                wedges = [[0]*c]
                for g in images:
                    for a, b in combinations(g, 2):
                        wedges.append([a[i]*b[j]-b[i]*a[j]
                                       for i, j in combinations(range(t), 2)])
                f = c*r-sum(factors(wedges, p, r))
                if is_cyc:
                    assert f == 0
                counts["gap"] += int(f == 0 and not is_cyc)
                if f < r:
                    assert all(cyclic(p, (r-f+1)//2, h) for h in images)
                    counts["wedge"] += 1
            if local[r, t]:
                assert best[t-2] >= r-L
                counts["down"] += 1
            for m in range(1, r+1):
                if best[t-2] >= m+C:
                    assert local[m, t]
                    counts["up"] += 1


def heights(p, rows):
    """Integers after clearing all relative lattice denominators."""
    d = len(rows[0])
    last = 0
    out = []
    for k in range(1, d+1):
        val = min(valuation(det([[r[j] for j in cols] for r in sub]), p, 80)
                  for sub in combinations(rows, k)
                  for cols in combinations(range(d), k))
        assert val < 80
        out.append(val-last)
        last = val
    assert out == sorted(out)
    return out


def towers(counts):
    gen = Random(331975)
    for p, d, nu in product((2, 3, 5), range(1, 5), range(4)):
        for _ in range(9):
            e = [gen.randrange(5) for _ in range(d+2)]
            E = max(e)
            rows = [[gen.randrange(-20, 21) for _ in range(d)] for _ in e]
            data = [[a*p**(E-h) for a in row] for row, h in zip(rows, e)]
            diff = [[a-b for a, b in zip(row, data[0])] for row in data[1:]]
            exps = [a-E for a in heights(p, diff)]
            # The first coordinate is the character. The last is killed locally.
            orders = (0,)*(d+1) + ((nu, 1) if nu else ()) + (0,)
            n = len(orders)
            g = [[[p**h]+row+([gen.randrange(p**nu), gen.randrange(p)] if nu else [])
                  +[gen.randrange(p)]] for row, h in zip(rows, e)]
            g.append([[0]*(n-1)+[1]])
            C = max(factors(torsion(p, orders)+sum(g, []), p, 40), default=0)
            assert C < 40 and all(-E <= s <= C for s in exps)
            counts["negative"] += int(exps[0] < 0)
            counts["positive"] += int(exps[-1] > 0)
            for r in range(max(1, E+nu), max(1, E+nu)+4):
                expected = [r+s for s in exps if r+s] + ([nu, 1] if nu else [])
                assert coin(p, r, orders, g, (1,)+(0,)*(n-1), C) == tuple(sorted(expected, reverse=True))
                counts["tower"] += 1


def main():
    from collections import Counter
    counts = Counter()
    e = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
    f = [[x] for x in e]
    for p in (2, 3):
        h = 4 if p == 2 else 3
        g = [[tuple(p*y for y in x)] for x in e]
        for k in (0, 1, 2):
            for signs in (f, g, [e], [e[:2], e[2:]], [sum(g[:2], []), e[2:]],
                          [[(1, -1, 0), (1, 0, -1)], [(1, 1, 1)]],
                          f+[[(1, 1, 1)], [(1, 0, -1)]],
                          [e[:2], e[1:], [e[0], e[2]]]):
                compare(p, h, (0, 0, k), signs, counts)
    towers(counts)
    assert all(counts[x] for x in ("C", "L", "nonlift", "gap", "negative", "positive", "literal"))
    print("Detection and intercepts", ", ".join(f"{k}={counts[k]}" for k in sorted(counts)))


if __name__ == "__main__":
    main()
