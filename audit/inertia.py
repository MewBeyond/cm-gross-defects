"""Ordinary unramified groups in abelian extensions of arbitrary type.

Check the local wedge quotient, then enumerate inertia profiles in two
different ways. The direct pass uses arbitrary minors, without pair labels.
"""
from collections import Counter
from itertools import combinations, product
from math import comb
from random import Random

import equivalent as pair
from layers import factors
from norms import restrictions, wedge
from octic import det, ident


p = pair.p
inertia = [[1]+[sign*t for t in e] for e in ident(4) for sign in (1, -1)]


def matrix_tests():
    gen = Random(530101)
    tests = 0
    for data in ((pair.T, pair.ALPHA, pair.A_GEN), (pair.B, pair.BETA, pair.B_GEN)):
        M = pair.compute(*data, 6)[1]
        R = restrictions(M)
        assert factors(R, p, 6) == [6, 6]
        for u in inertia:
            assert not factors(R + [wedge(u, a) for a in ident(5)], p, 1)
        for r in range(1, 7):
            for _ in range(16):
                s = [gen.randrange(r+1) for u in inertia]
                N = [[t*p**j for t in v] for j, v in zip(s, inertia)]
                relations = R + [wedge(v, a) for v in N for a in ident(5)]
                h = min(s)
                assert factors(relations, p, r) == ([h, h] if h else [])
                tests += 1
    print("Inertia wedges: 16 surjections, mixed exponents checked:", tests)


def exhaustive(r):
    # All nonzero maximal determinants are units. The index exponent is
    # the minimum sum of weights in a basis. Adjoining an extra vector
    # of weight zero measures its order in the quotient by the index drop.
    bases = []
    for subset in combinations(range(8), 5):
        m = det([inertia[i] for i in subset])
        if m:
            assert m % p
            bases.append(subset)
    assert len(bases) == 32
    weights = Counter()
    checked = 0
    profiles = set()
    for s in product(range(r+1), repeat=8):
        peak = [10*r+1]*8
        total = 10*r+1
        for a, b, c, d, e in bases:
            w = s[a]+s[b]+s[c]+s[d]+s[e]
            total = min(total, w)
            for i in (a, b, c, d, e):
                if w-s[i] < peak[i]:
                    peak[i] = w-s[i]
        actual = tuple(max(0, total-x) for x in peak)
        # Compute the group independently by elimination modulo p^r.
        div = factors([[t*p**j for t in v] for j, v in zip(s, inertia)], p, r)
        assert sum(div) == total
        if min(s) == 0 and s == actual:
            profiles.add(s)
            weights[tuple(div)] += 1
        checked += 1
    return checked, profiles, weights


def canonical(r):
    profiles = set()
    weights = Counter()
    for m in range(r+1):
        for a in product(range(r+1), repeat=4):
            if min(a):
                continue
            choices = [[(v, v)] if v >= m else [(v, m), (m, v)] for v in a]
            for z in product(*choices):
                s = sum(z, ())
                assert s not in profiles
                profiles.add(s)
                weights[tuple(t for t in sorted((m,)+a) if t)] += 1
    return profiles, weights


def all_types(n):
    # Coefficients obtained directly from the five labels of total weight n.
    return sum(2**sum(t < n-sum(a) for t in a)
               for a in product(range(n+1), repeat=4)
               if min(a) == 0 and sum(a) <= n)


def series(n):
    # Extract the coefficient of the rational function using (1-T)^(-4).
    def q(u):
        return comb(u+3, 3) if u >= 0 else 0
    v = q(n)-q(n-4)
    for i in range(4):
        for b in range(i+1, n+1, i+1):
            v += (-1)**i*comb(4, i)*2**(4-i)*(q(n-b)-q(n-b-4+i))
    return v


def main():
    matrix_tests()
    checked, s, a = exhaustive(3)
    assert (s, a) == canonical(3)
    assert a[()] == 1
    counts = [20, 38, 28, 8, 0]
    for j in (1, 2, 3):
        assert [a[(j,)*t] for t in range(1, 6)] == counts
    # A and N for torsion-free quotients are encoded by the same zero
    # and positive labels as at any constant positive finite exponent.
    print("Inertia profiles:", checked, "tested,", len(s), "distinct with vanishing")
    print("Vanishing counts for equal factors of ranks 1 to 5:", counts)
    terms = [series(i) for i in range(21)]
    assert [all_types(i) for i in range(21)] == terms
    assert [sum(v for k, v in a.items() if sum(k) == i) for i in range(4)] == terms[:4]
    print("Ordinary vanishing by degree, index exponents 0 to 20:", terms)


if __name__ == "__main__":
    main()
