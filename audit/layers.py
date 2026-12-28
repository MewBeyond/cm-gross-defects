"""Finite layers: local kernels, elementary divisors and projective counts.

For each tuple we compute a presentation from the images of the local
groups, without taking an exterior product. In separate tests we solve
the four exterior equations and compare their integral frames. All
linear algebra is over the indicated ring, including at nonunit pivots.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

import equivalent as pair
from octic import det, ident, inverse, mul

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def valuation(x, p, r):
    x %= p**r
    if not x:
        return r
    d = 0
    while x % p == 0:
        d += 1
        x //= p
    return d


def factors(rows, p, r):
    """Exponents of the cyclic factors of the cokernel modulo p^r."""
    q = p**r
    a = [[x % q for x in row] for row in rows]
    order = []
    n = len(rows[0])
    for k in range(n):
        best = (r, 0, 0)
        for i in range(k, len(a)):
            for j in range(k, n):
                x = a[i][j]
                if x % p:
                    best = (0, i, j)
                    break
                if x:
                    best = min(best, (valuation(x, p, r), i, j))
            if best[0] == 0:
                break
        d, i, j = best
        if d == r:
            order.extend([r]*(n-k))
            break
        a[i], a[k] = a[k], a[i]
        for row in a:
            row[k], row[j] = row[j], row[k]
        h = p**d
        s = pow(a[k][k]//h, -1, q)
        pivot = [x*s % q for x in a[k]]
        assert pivot[k] == h and all(x % h == 0 for x in pivot[k:])
        # The pivot row and column can both be cleared because h divides every entry.
        for i in range(k+1, len(a)):
            assert a[i][k] % h == 0
            c = a[i][k]//h
            for j in range(k+1, n):
                a[i][j] = (a[i][j]-c*pivot[j]) % q
        if d:
            order.append(d)
    assert sorted(order) == order
    return order


def genus(M, xi, p, r):
    """Compute the coinvariants via local norm subgroups, including zero images."""
    q = p**r
    a, *x = xi
    assert any(c % p for c in xi)
    rel = []
    for i, (row, e) in enumerate(zip(M, ident(4))):
        for sign in (1, -1):
            u = [1] + [sign*t for t in e]
            v = [0] + [sign*t for t in row]
            s = (a+sign*x[i]) % q
            t = sign*sum(c*d for c, d in zip(row, x)) % q
            d = min(valuation(s, p, r), valuation(t, p, r))
            if d == r:
                rel.extend([u, v])
                continue
            h = p**d
            s //= h
            t //= h
            if s % p == 0:
                s, t, u, v = t, s, v, u
            # A primitive vector orthogonal to the divided linear form
            # and the required multiple of a complementary vector.
            assert s % p
            rel.append([s*y-t*z for z, y in zip(u, v)])
            if d:
                rel.append([(q//h)*z for z in u])
    assert all(sum(b*c for b, c in zip(row, xi)) % q == 0 for row in rel)
    exps = factors(rel, p, r)
    # The cyclic quotient of order p^r splits off over Z/p^r.
    assert exps and exps[-1] == r and len(exps) <= 2
    return exps[0] if len(exps) == 2 else 0


def pencil(M, p, q, second):
    """Solve four equations simultaneously. Column order is 01,02,03,12,13,23."""
    rows = [[M[i][k] if i == j else -M[i][j] if i == k else 0
             for j, k in combinations(range(4), 2)] for i in range(4)]
    solution = mul(inverse([row[2:] for row in rows], q),
                   [[-x for x in row[:2]] for row in rows], q)
    block = ident(2) + solution
    assert mul(rows, block, q) == [[0, 0]]*4
    a, b = (list(c) for c in zip(*block))

    def pf(t):
        x, y, z, u, v, w = [h+t*k for h, k in zip(a, b)]
        return (x*w-y*v+z*u) % q

    m = [j for j in range(p) if pf(j) % p == 0]
    A = (pf(1)+pf(-1)-2*pf(0))*pow(2, -1, q) % q
    B = (pf(1)-pf(0)-A) % q
    C = pf(0)
    l = (-M[3][1]*M[1][2]*pow(M[1][3], -1, q)
         + M[3][2]*M[2][1]*pow(M[2][3], -1, q)) % q
    assert [i % p for i in [*a, *b, A, B, C, B*B-4*A*C, l]] == (
        [1, 0, 56, 84, 100, 99, 0, 1, 90, 78, 90, 80, 62, 91, 56, 49, 42] if second else
        [1, 0, 37, 92, 65, 74, 0, 1, 40, 83, 8, 13, 80, 33, 44, 38, 66])
    assert m == ([66, 71] if second else [])
    out = []
    for t in m:
        n = p
        while n < q:
            t += (-pf(t)//n * pow(2*A*t+B, -1, p) % p)*n
            n *= p
            assert pf(t) % n == 0
        data = [(u+t*v) % q for u, v in zip(a, b)]
        _, y, z, u, v, _ = data
        frame = [[1, 0], [0, 1], [-u % q, y], [-v % q, z]]
        assert [det([i, j]) % q for i, j in combinations(frame, 2)] == data
        assert all(x % p for x in data)
        image = mul(M, frame, q)
        slopes = []
        for w, h in zip(frame, image):
            j = 0 if w[0] % p else 1
            k = h[j]*pow(w[j], -1, q) % q
            assert h == [k*u % q for u in w]
            slopes.append(k)
        reduced = [x % p for row in frame[2:] for x in row] + [c % p for c in slopes]
        assert reduced == {66: [20, 66, 20, 37, 70, 71, 75, 21],
                           71: [34, 71, 75, 83, 65, 84, 80, 44]}[t % p]
        out.append(frame)
    if second:
        assert det([x+y for x, y in zip(*out)]) % p == 66
    return out


def vector(M, x, q):
    return [sum(a*b for a, b in zip(row, x)) % q for row in M]


def predict(xi, frames, p, r):
    q = p**r
    a, *x = xi
    u, v = frames
    b, c, d, f = vector(inverse([i+j for i, j in zip(u, v)], q), x, q)
    x1 = vector(u, [b, c], q)
    x2 = vector(v, [d, f], q)

    def depth(left, right):
        return max(0, min(min(valuation(a, p, r), valuation(y, p, r))-valuation(z, p, r)
                          for z, y in zip(left, right)))

    s, t = depth(x1, x2), depth(x2, x1)
    assert not s*t
    return s+t


def count(p, r, m):
    if m > r:
        return 0
    return 2*p**(r-1)*((p-3)*p**(3*(r-m)) + 4*(p-1)*sum(
        p**(3*k) for k in range(r-m)))


def tiny():
    # A separate split model. Wedge-null reductions are the only
    # reductions above which a nonzero class at level two is possible.
    p, q = 5, 25
    u = [[1, 0], [0, 1], [1, 1], [1, 2]]
    v = [[1, 0], [0, 1], [1, 2], [2, 1]]
    B = [a+b for a, b in zip(u, v)]
    M = mul([a+[2*x for x in b] for a, b in zip(u, v)], inverse(B, q), q)
    assert det(M) % p and det([[x*y for x in a for y in b] for a, b in zip(u, v)]) % p
    hist, visited = [Counter(), Counter()], 0
    for i in range(5):
        for data in product(range(p), repeat=4-i):
            xi = [0]*i+[1]+list(data)
            h = genus(M, xi, p, 1)
            assert h == predict(xi, (u, v), p, 1)
            hist[0][h] += 1
            # Inertia and uniformizer coordinates of the eight restrictions.
            equations = []
            for j, row in enumerate(M):
                for s in [1, -1]:
                    a = [1]+[s*t for t in ident(4)[j]]
                    b = [0]+[s*t for t in row]
                    l, k = vector([a, b], xi, p)
                    equations.append([l*y-k*x for x, y in zip(a, b)])
            if factors(equations, p, 1) == [1]:
                hist[1][0] += p**4
                continue
            # Try every lift of every other reduction, including the eight deleted points.
            visited += 1
            for high in product(range(p), repeat=4):
                lift = list(high)
                lift.insert(i, 0)
                z = [a+p*b for a, b in zip(xi, lift)]
                b = genus(M, z, p, 2)
                assert b == predict(z, (u, v), p, 2)
                hist[1][b] += 1
    assert visited == 2*(p+1)
    for r, H in enumerate(hist, 1):
        assert sum(H.values()) == (p**5-1)//(p-1)*p**(4*(r-1))
        for m in range(1, r+1):
            assert H[m] == count(p, r, m)-count(p, r, m+1)
    print("Small model: all", sum(hist[1].values()), "directions,", visited*p**4,
          "direct lifts, coinvariant counts", [hist[1][i] for i in range(3)])


def check_layers():
    p, r = pair.p, 5
    q = p**r
    first = pair.compute(pair.T, pair.ALPHA, pair.A_GEN, r)[1]
    M = pair.compute(pair.B, pair.BETA, pair.B_GEN, r)[1]
    assert not pencil(first, p, q, False)
    frames = pencil(M, p, q, True)
    tests = 0
    for z in [[1, 0, 0, 0, 0], [1, 1, -1, 0, 0], [0, 0, 0, 1, 0]]:
        assert genus(M, z, p, r) == genus(first, z, p, r) == 0
    for j in (0, 1):
        f, g = frames[j], frames[1-j]
        # Direct local-kernel presentations at all 102 residue points per plane.
        counts = Counter()
        for x, y in [(1, s) for s in range(p)] + [(0, 1)]:
            xi = [0]+vector(f, [x, y], q)
            counts[genus(M, xi, p, 1)] += 1
            assert genus(first, xi, p, 1) == 0
        assert counts == {1: 98, 0: 4}
        # Approach each missing point to every testable depth,
        # with independent scalar and transverse perturbations.
        for i, (a, b) in enumerate(f):
            c, d = g[i]
            k = 0 if a % p else 1
            for e in range(1, r+1):
                z = [-b, a]
                z[k] += p**e
                u = vector(f, z, q)
                assert valuation(u[i], p, r) == e
                for m in range(1, r+1):
                    for level in range(1, r+1):
                        h = max(0, min(level, m)-e)
                        xi = [p**m] + u
                        assert genus(M, xi, p, level) == h
                        assert genus(first, xi, p, level) == 0
                        tests += 2
                    for t in ([1, 1], [-d, c], [1, 0], [0, 1]):
                        v = vector(g, [p**m*x for x in t], q)
                        for s in (0, p**e, p**(m+e)):
                            xi = [s]+[x+y for x, y in zip(u, v)]
                            assert genus(M, xi, p, r) == predict(xi, frames, p, r)
                            tests += 1
        # Vectors avoiding all punctures.
        for s in range(p):
            u = vector(f, [1, s], q)
            if all(a % p for a in u):
                for m in range(1, r+1):
                    assert genus(M, [p**m]+u, p, r) == m
                    tests += 1
    assert [count(p, r, r) for r in range(1, 8)] == [196*p**k for k in range(7)]
    print("Local presentations at 101: 204 residue points and", tests,
          "layer tests through precision", q)
    print("Orders at least 101, 101^2 in layer two", [count(p, 2, m) for m in (1, 2)])


def distribution():
    """Exact delay and order probabilities against finite-level counts."""
    for p in (5, 101):
        base = (p**5-1)//(p-1)
        z = Fraction(1, p**3)
        total = Fraction(2, base)*(p-3 + 4*(p-1)*z/(1-z))
        for m in range(1, 17):
            h = Fraction(2, base)*z**(m-1)
            acc = Fraction(0)
            for e in range(25):
                r = e+m
                acc += h*(4*(p-1)*z**e if e else p-3)
                seen = Fraction(count(p, r, m), base*p**(4*(r-1)))
                assert seen == acc
                tail = h*4*(p-1)*z**(e+1)/(1-z)
                assert seen+tail == total*z**(m-1)
        print("Probability of nonzero tower module in split model at", p, total)


def disks():
    # The singular boundary can also be tested without diagonalizing the quotient.
    p, r = pair.p, 8
    q = p**r
    M = pair.compute(pair.B, pair.BETA, pair.B_GEN, r)[1]
    frames = pencil(M, p, q, True)
    tested = 0
    for f, g in [frames, frames[::-1]]:
        for i in range(4):
            # Fix one other row of u at 1. The indicated rows of u and v vanish.
            j = (i+1) % 4
            fx = mul(f, inverse([f[i], f[j]], q), q)
            gx = mul(g, inverse([g[i], g[j]], q), q)
            for m in range(1, r):
                v = vector(gx, [0, p**m], q)
                for e in range(1, r+1):
                    u = vector(fx, [p**e, 1], q)
                    xi = [0] + [(a+b) % q for a, b in zip(u, v)]
                    for t in {1, e, min(e+1, r), min(e+m, r), r}:
                        assert genus(M, xi, p, t) == min(m, max(t-e, 0))
                        tested += 1
            # Independently vary the cap with a pure cyclotomic perturbation.
            for e in range(r):
                w = next(c for c in range(1, p) if all(
                    (a*c+b) % p for a, b in fx)) if not e else p**e
                u = vector(fx, [w, 1], q)
                for n in range(1, r+1):
                    xi = [p**(n+e)] + u
                    assert genus(M, xi, p, r) == min(n, r-e)
                    tested += 1
    print("Eight boundary disks and growth laws through precision", q, "tests", tested)


def main():
    tiny()
    check_layers()
    distribution()
    disks()


if __name__ == "__main__":
    main()
