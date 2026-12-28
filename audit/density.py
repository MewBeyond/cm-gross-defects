"""Localization of ideal classes. Compare conjugate cubic characters.

The prime 419 is a witness of support two. The density test uses both
oriented Frobenius cycles and direct images over the three-element field.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product, combinations
from math import prod

import equivalent as g
from classgroups import test_norm, at, primes
from octic import det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

DATA = [
    (51, 24, 0, [-5755, 2936, -352, 10, 2432, -1832, 412, -28]),
    (143, 110, 1, [-440316, 337229, -70913, 4524, -28963, -3840, 12063, -1413]),
    (305, 123, -1, [465, -59536, 25060, -2253, 655760, -623280, 171932, -13304]),
    (360, 144, 0, [1347, -87, -151, 18, -3168, 3188, -944, 76]),
]
I = range(4)
V = list(product(range(3), repeat=4))
S = g.S


def signed():
    for f in permutations(I):
        sign = prod((-1 if f[i] > f[j] else 1) for i, j in combinations(I, 2))
        for a in product([-1, 1], repeat=4):
            b = tuple(x*sign for x in a)
            if all(a[i]*S[i][j] == b[j]*S[f[i]][f[j]] for i in I for j in I):
                yield f, a, b


def mat(x):
    return tuple(sum(a*b for a, b in zip(row, x)) % 3 for row in S)


def act(f, a, x):
    y = [0]*4
    for i in I:
        y[f[i]] = x[i]*a[i] % 3
    return tuple(y)


def image(f, a):
    return {tuple((i-j) % 3 for i, j in zip(act(f, a, x), x)) for x in V}


def cycles(f, a):
    unseen = set(product(I, (1, -1)))
    while unseen:
        first = min(unseen)
        i, s = first
        labels = []
        while (i, s) in unseen:
            labels.append((i, s))
            unseen.remove((i, s))
            i, s = f[i], s*a[i]
        assert (i, s) == first
        yield labels


def survives(orbits, x):
    return all(sum(s*x[i] for i, s in row) % 3 == 0 for row in orbits)


def witness():
    assert 419 in primes(419)
    assert len({r for r, y, h, v in DATA}) == 4
    for r, y, h, v in DATA:
        assert pow(-r, 209, 419) == 1
        test_norm(g.B, v, 419**8*101**(8*abs(h)), 0)
        at(g.B, v, 419, r, y, 8)
        if h:
            at(g.B, v, 101, 1, h*6, 8)
    assert sum(bool(h) for r, y, h, v in DATA) == 2
    words = {v for v in V if sum(bool(x) for x in v) == 2}
    assert all(any(mat(v)) for v in words)
    w = next(iter(words))
    orbit = {act(f, b, w) for f, a, b in signed()}
    assert orbit == words and any(det([list(r) for r in rs]) % 3 for rs in combinations(orbit, 4))
    print("Prime 419: four ideal identities, one orbit of 24 vectors of weight two")


def counts():
    table = Counter()
    ratios = Counter()
    assert len(set(signed())) == 48
    for f, a, b in signed():
        x, y = image(f, a), image(f, b)
        left = list(cycles(f, a))
        right = list(cycles(f, b))
        shape = tuple(sorted(map(len, left)))
        assert shape == tuple(sorted(map(len, right)))
        assert {v for v in V if survives(left, v)} == x
        assert {v for v in V if survives(right, v)} == y
        assert {mat(v) for v in y} <= x
        n = 0
        for v in V:
            assert mat(act(f, b, v)) == act(f, a, mat(v))
            first = survives(left, mat(v))
            second = survives(right, v)
            assert (first, second) == (mat(v) in x, v in y)
            ratios[first, second] += 1
            n += first
        table[shape, len(y), n] += 1
    assert table == {
        ((1,)*8, 1, 9): 1, ((1, 1, 2, 2, 2), 9, 27): 12,
        ((1, 1, 3, 3), 9, 27): 8, ((2,)*4, 81, 81): 1,
        ((2, 6), 81, 81): 8, ((4, 4), 81, 81): 6, ((8,), 81, 81): 12,
    }
    assert sum(ratios.values()) == 3888 and not ratios[False, True]
    row = [Fraction(ratios[i, j], 3888) for i, j in [(True, True), (True, False), (False, False)]]
    assert row == [Fraction(148, 243), Fraction(23, 243), Fraction(8, 27)]
    print("Cubic survival at both, first only, neither for 3888 elements", *(str(v) for v in row))


if __name__ == "__main__":
    witness()
    counts()
