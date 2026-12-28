"""Ideal identities for the two class groups, using norms and reductions."""
from itertools import product

from classbound import primes
import equivalent as g
from octic import value, norm, derivative

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

SMALL = [3589, -2111, 360, -19]
CHECKS = [
    [(17, 15, 6, "010100"), (23, 17, 11, "111000"), (31, 22, 3, "101010"),
     (37, 9, 18, "011101"), (43, 29, 10, "110101"), (67, 18, 7, "101001")],
    [(17, 7, 8, "000010"), (23, 6, 3, "100010"), (31, 22, 5, "101010"),
     (37, 24, 9, "001111"), (43, 29, 2, "110101"), (59, 57, 7, "111001")],
]

# For the first relation on each side the root is that of the integral generator.
FOUR = [
    (107, 51, 7, [-65, 55, -14, 1, 105, -98, 27, -2]),
    (179, 12, 72, [217, -123, 20, -1, -1, 0, 0, 0]),
]
RELATIONS = [
    [(-1, 1, [35, -43, 13, -1, 123, -109, 28, -2]),
     (1, 0, [80, -41, 4, 0, -89, 86, -25, 2]),
     (3, 1, [277, -202, 37, -2, -7, 36, -20, 2])],
    [(-9, 1, [2785, -1953, 415, -27, 1123, -604, 16, 5]),
     (-11, 0, [-25177, 21132, -5022, 345, -3928, 2041, -13, -25]),
     (-5, 1, [-567, 489, -123, 9, 71, -186, 92, -9])],
]


def squares(side):
    tests = CHECKS[side]
    d = g.B if side else g.T
    m, pi = (g.B_GEN if side else g.A_GEN)[0]
    assert m == (24 if side else 8)
    mat = []
    for q, t, y, digits in tests:
        assert q in primes(100)
        assert value(g.F, t) % q == (value(d, t)+y*y) % q == 0
        assert value(derivative(g.F), t) % q and 2*y % q
        z = value(pi[:4], t)+y*value(pi[4:], t) if side else value(pi, y)
        row = [-1]+[value(u, t) for u in g.UNITS]+[z, 2]
        syms = [pow(x, (q-1)//2, q) for x in row]
        assert all(x in (1, q-1) for x in syms)
        v = [int(x != 1) for x in syms]
        assert v == list(map(int, digits))
        mat.append(v)
    assert sum(not any(sum(a*b for a, b in zip(r, c)) % 2 for r in mat)
               for c in product(range(2), repeat=6)) == 1


def test_norm(rad, v, n, ram):
    a, b = v[:4], v[4:]
    nr = g.add(g.prod_f(a, a), g.prod_f(rad, b, b))
    assert norm(g.F, nr) == n*16**ram
    if ram:
        assert all(x % 2 == 0 for x in nr)


def at(rad, v, q, t, y, k):
    # Test membership in a power of a degree-one prime by lifting the two roots.
    assert q in primes(419)
    Q = q**k
    assert value(g.F, t) % q == (value(rad, t)+y*y) % q == 0
    assert value(derivative(g.F), t) % q and 2*y % q
    for _ in range(k):
        t = (t-value(g.F, t)*pow(value(derivative(g.F), t), -1, Q)) % Q
        y = (y-(y*y+value(rad, t))*pow(2*y, -1, Q)) % Q
    assert value(g.F, t) % Q == (value(rad, t)+y*y) % Q == 0
    assert (value(v[:4], t)+y*value(v[4:], t)) % Q == 0


def verify(side):
    squares(side)
    d = g.B if side else SMALL
    assert norm(g.F, d) == 97
    q, t, y, v = FOUR[side]
    test_norm(d, v, q*q, 1)
    at(d, v, q, t, y, 2)
    tags = g.BETA if side else [
        u*pow(t-2, -1, 101) % 101 for t, u in zip(g.THETA, g.ALPHA)]
    for i, (k, ram, v) in enumerate(RELATIONS[side], 1):
        test_norm(d, v, 101**(abs(k)+1), ram)
        at(d, v, 101, g.THETA[i], tags[i], 1)
        at(d, v, 101, g.THETA[0], tags[0] if k > 0 else -tags[0], abs(k))
    assert any(d for k, d, v in RELATIONS[side])
    m = 24 if side else 8
    assert 96//(4*m) == (1 if side else 3)
    print("Field", side+1, "order at first prime", m, "order after removing 101-classes", 96//(2*m))


def main():
    assert g.prod_f(SMALL, [-2, 1], [-2, 1]) == g.T
    verify(0)
    verify(1)


if __name__ == "__main__":
    main()
