"""A second route to the logarithms and to the octic character equations.

The first route expands a power series. Here we take high integer powers
modulo a larger prime power, then divide out the valuation of the exponent.
The two computations share only the certified polynomials and root lifts.
"""
from math import comb
from random import Random

import octic


if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def valuation(n, p):
    assert n
    d = 0
    while not n % p:
        d += 1
        n //= p
    return d, n


def difference(u, p, digits, n):
    assert u % p == 1
    scale = p**n
    residue = pow(u, scale, scale * p**digits) - 1
    assert residue % scale == 0
    return residue // scale


def series(u, p, digits):
    """For j >= 2*digits, j - ord_p(j) >= digits."""
    z = u-1
    q = p**digits
    assert z % p == 0
    s = 0
    for j in range(1, 2*digits):
        v, unit = valuation(j, p)
        assert z**j % (p**v) == 0
        s += (-1)**(j-1) * (z**j // p**v) * pow(unit, -1, q)
    return s % q


def logarithm(n, p, digits):
    """The branch vanishing on p, computed modulo p^digits."""
    _, u = valuation(n, p)
    q = p**digits
    a = pow(u, p-1, q)
    b = difference(a, p, digits, digits+2)
    assert b == difference(a, p, digits, digits+3)
    return b * pow(p-1, -1, q) % q


def local_tests(rng):
    tests = 0
    for p in (2, 3, 5, 7, 11, 509, 1619):
        for n in range(5):
            m = p**n
            for j in range(24):
                a, b = comb(m-1, j), comb(m-1, j+1)
                assert (j+1)*comb(m, j+1) == m*a
                assert (j+1)*b == (m-j-1)*a
        for digits in (2, 3, 6, 9):
            q = p**digits
            assert logarithm(p, p, digits) == logarithm(-1, p, digits) == 0
            for j in range(40):
                x = p*rng.randrange(-q, q)
                y = p*rng.randrange(-q, q)
                u, v = 1+x, 1+y
                a, b = series(u, p, digits), series(v, p, digits)
                assert a == difference(u, p, digits, digits+2)
                assert a == logarithm(u, p, digits)
                assert (a+b) % q == logarithm(u*v*p**(j % 3), p, digits)
                if x and (p > 2 or not x % 4):
                    assert (a-x) % p**min(digits, 1+valuation(x, p)[0]) == 0
                tests += 1
    print("Local binomial limits, series, kernel and product tests", tests)


def scaled(n, p, digits):
    b = (p-1)*logarithm(n, p, digits+1)
    assert b % p == 0
    return b//p % p**digits


def disc_tests(rng):
    count = 0
    for p in (2, 3, 5, 7, 11, 509, 1619):
        g = 1 + p*p
        for digits in (3, 5, 8):
            q, r = p**digits, p**(digits-2)
            d = series(g, p, digits)
            assert valuation(d, p)[0] == 2
            inv = pow(d//(p*p), -1, r)
            # Check the order in each finite quotient and recover the
            # exponent from logarithms, including close and equal inputs.
            assert pow(g, r, q) == 1 and pow(g, r//p, q) != 1
            data = range(r) if r <= 1024 else [rng.randrange(r) for _ in range(64)]
            for i in data:
                x = 1+p*p*i
                a = series(x, p, digits)
                n = (a//(p*p))*inv % r
                assert pow(g, n, q) == x
                for y in (1, x, 1+p*p*rng.randrange(r)):
                    b = series(y, p, digits)
                    assert valuation((x-y) % q + q, p)[0] == valuation((a-b) % q + q, p)[0]
                count += 1
    print("Small principal units, distances and generator coordinates", count)


def trace_tests(p, roots, q):
    """Trace of each power on the integral power basis, by multiplication."""
    row = [1]+[0]*7
    for n in range(49):
        t = row[:]
        tr = 0
        for j in range(8):
            tr += t[j]
            t = [a - t[-1]*c for a, c in zip([0]+t[:-1], octic.G)]
        assert (tr-sum(pow(r, n, q) for r in roots)) % q == 0
        row = [a - row[-1]*c for a, c in zip([0]+row[:-1], octic.G)]


def principal(rng):
    tested = 0
    for p in (509, 1619):
        digits = 5
        q = p**digits
        data = octic.GENERATORS[p]
        pos = [octic.lift(r, p, digits+4) for r, _, _ in data]
        roots = pos + [-r for r in pos]
        trace_tests(p, roots, q)
        ordinary = [[c+t*t for t in roots] for c in (1, 2, 3)]
        generators = [[octic.value(g, e*t) for t in roots]
                      for e in (1, -1) for _, _, g in data]
        h = [n for _, n, _ in data]*2
        rows = []
        for i, values in enumerate(ordinary + generators):
            logs = [scaled(u, p, digits) for u in values]
            vals = [valuation(u, p)[0] for u in values]
            assert sum(logs) % q == 0
            if i < 3:
                assert not any(vals) and logs[:4] == logs[4:]
            else:
                assert vals == [int(j == i-3)*h[j] for j in range(8)]
            rows.append((logs, vals))
        unit_rows = [r[:4] for r, _ in rows[:3]]
        R = [[(r[k]-r[k+4])*pow(h[i], -1, q) % q for k in range(4)]
             for i, (r, _) in enumerate(rows[3:7])]
        assert (unit_rows, R) == octic.logs(p, digits)
        assert all(2 % m == 0 for m in h)
        for trial in range(48):
            # Take a product with positive and negative exponents. Remove
            # valuations, using an extra multiple of p to clear all denominators.
            degrees = [rng.randint(-3, 5) for _ in rows]
            a, *x = [rng.randrange(q) for _ in range(5)]
            rx = [sum(r*s for r, s in zip(row, x)) for row in R]
            s = [a+e*t for e in (1, -1) for t in x]
            t = rx + [-v for v in rx]
            val = [sum(d*v[i] for d, (_, v) in zip(degrees, rows)) for i in range(8)]
            logs = [sum(d*u[i] for d, (u, _) in zip(degrees, rows)) for i in range(8)]
            assert (sum(v*r for v, r in zip(s, logs))-sum(v*r for v, r in zip(t, val))) % q == 0
            # Independently form the local unit parts of the same product.
            for j in range(8):
                w = 1
                for d, line in zip(degrees, ordinary + generators):
                    w *= pow(valuation(line[j], p)[1], d, q*p)
                assert (scaled(w, p, digits)-logs[j]) % q == 0
            shift = max(0, -min(val)) + (trial % 3)
            exps = [2*(v+shift)//m for v, m in zip(val, h)]
            assert [a*b for a, b in zip(exps, h)] == [2*(v+shift) for v in val]
            rest = [(2*logs[j]-sum(n*w[j] for n, (w, _) in zip(exps, rows[3:]))) % q
                    for j in range(8)]
            assert rest[:4] == rest[4:]
            tested += 1
    print("Power-basis traces", 98, "principal tests with signed exponents", tested)


if __name__ == "__main__":
    rng = Random(47779)
    local_tests(rng)
    principal(rng)
    disc_tests(rng)
