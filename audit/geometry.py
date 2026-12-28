"""Small exact models. These tests do not use the formal proof, number-field
code or floating point. The direct definition uses sets of local multiples.
"""
from itertools import combinations, combinations_with_replacement, product
from random import Random

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def dot(r, x, p):
    return sum(a*b for a, b in zip(r, x)) % p


def axpy(x, a, y, p):
    return tuple((u+a*v) % p for u, v in zip(x, y))


def basis(n):
    return [tuple(int(i == j) for i in range(n)) for j in range(n)]


def proj(n, p):
    for i in range(n):
        for t in product(range(p), repeat=n-1-i):
            yield (0,)*i + (1,) + t


def rref(rows, n, p):
    b = [list(r) for r in rows]
    j0 = 0
    pivots = []
    for c in range(n):
        i = next((i for i in range(j0, len(b)) if b[i][c] % p), None)
        if i is None:
            continue
        b[j0], b[i] = b[i], b[j0]
        s = pow(b[j0][c], -1, p)
        b[j0] = [a*s % p for a in b[j0]]
        for j, r in enumerate(b):
            z = r[c]
            if j != j0 and z:
                b[j] = [(a-z*d) % p for a, d in zip(r, b[j0])]
        pivots.append(c)
        j0 += 1
    return tuple(tuple(r) for r in b[:j0]), pivots


def rank(rows, n, p):
    return len(rref(rows, n, p)[1])


def ker(rows, n, p):
    b, pivots = rref(rows, n, p)
    out = []
    for j in range(n):
        if j not in pivots:
            v = [int(i == j) for i in range(n)]
            for i, c in enumerate(pivots):
                v[c] = -b[i][j] % p
            out.append(tuple(v))
    return out


def image(pair, x, p):
    return tuple(dot(r, x, p) for r in pair)


def eqs(pairs, x, p, exact=True):
    out = []
    for pair in pairs:
        a, b = image(pair, x, p)
        if not (a or b):
            if exact:
                out.extend(pair)
        else:
            out.append(tuple((a*v-b*u) % p for u, v in zip(*pair)))
    return out


def size(pairs, x, p, exact=True):
    return len(x) - rank(eqs(pairs, x, p, exact), len(x), p)


def all_local_tests():
    # Up to change of local basis, a two-component restriction is its row space.
    total = 0
    overestimates = 0
    for p, n, top in [(2, 3, 4), (3, 3, 3), (5, 2, 3)]:
        directions = list(proj(n, p))
        rows = {rref([u, v], n, p)[0] for u in directions for v in directions}
        local = [t + ((0,)*n,)*(2-len(t)) for t in sorted(rows)] + [((0,)*n,)*2]
        images = [[image(t, x, p) for x in directions] for t in local]
        allowed = {}
        wedge = {}
        for i, ys in enumerate(images):
            for j, x in enumerate(ys):
                ax = {(a*x[0] % p, a*x[1] % p) for a in range(p)}
                allowed[i, j] = {k for k, y in enumerate(ys) if y in ax}
                wedge[i, j] = {k for k, y in enumerate(ys) if (x[0]*y[1]-x[1]*y[0]) % p == 0}
        for length in range(1, top+1):
            for test in combinations(range(len(local)), length):
                if any(not any(any(images[i][k]) for i in test) for k in range(len(directions))):
                    continue
                loc = [local[i] for i in test]
                exact = [set.intersection(*(allowed[i, j] for i in test)) for j in range(len(directions))]
                loose = [set.intersection(*(wedge[i, j] for i in test)) for j in range(len(directions))]
                dims = [size(loc, v, p) for v in directions]
                for j, x in enumerate(directions):
                    total += 1
                    d = dims[j]
                    assert (p-1)*len(exact[j])+1 == p**d
                    assert (p-1)*len(loose[j])+1 == p**size(loc, x, p, False)
                    assert 1 <= d and exact[j] <= loose[j]
                    assert all(exact[k] <= exact[j] and loose[j] <= loose[k] for k in exact[j])
                    # Cutting by one nonzero local image removes exactly one dimension.
                    for i in test:
                        if any(images[i][j]):
                            cut = [k for k in exact[j] if not any(images[i][k])]
                            assert (p-1)*len(cut)+1 == p**(d-1)
                    if exact[j] != loose[j]:
                        overestimates += 1
                        assert any(not any(images[i][j]) for i in test)
                    # A field with more elements than places sees every open stratum.
                    if p > length:
                        assert {dims[k] for k in exact[j]} == set(range(1, d+1))
                        if len(loose[j]) > 1:
                            assert any(dims[k] >= 2 for k in loose[j])
    assert overestimates
    # Thin over F2 but all three projective points are punctures.
    tests = [(v, (0, 0)) for v in proj(2, 2)]
    assert all(size(tests, x, 2) == 1 and size(tests, x, 2, False) == 2 for x in proj(2, 2))
    print("Local incidence tests", total, "strict wedge gaps", overestimates)


def signed(pairs, p):
    out = []
    for a, b in pairs:
        for s in (1, -1):
            out.append(((1,)+tuple(s*v % p for v in a), (0,)+tuple(s*v % p for v in b)))
    return out


def support(rows, x, p, drop_zero=False):
    y = [dot(r, x, p) for r in rows]
    keep = [i for i, v in enumerate(x) if v]
    zero = [i for i, v in enumerate(x) if not v and not y[i]]
    active = [[(rows[i][j] - (y[i]*pow(x[i], -1, p) if i == j else 0)) % p
               for j in keep] for i in keep]
    extra = [[rows[i][j] for j in keep] for i in zero]
    return len(keep) - rank(active + ([] if drop_zero else extra), len(keep), p)


def split_tests():
    # The appended row example, including an exact unit minor over Z.
    r0 = [(1, 0, 0), (0, 2, 0), (1, -1, 1)]
    x0 = (1, 1, 0)
    assert [sum(a*b for a, b in zip(row, x0)) for row in r0] == [1, 2, 0]
    assert r0[2][:2] == (1, -1)
    assert support(r0, x0, 5) == 1 and support(r0, x0, 5, True) == 2
    count = punctures = mixed = 0
    rng = Random(820883)
    for p, n, trials in [(2, 3, 0), (3, 2, 0), (3, 3, 80), (5, 4, 24)]:
        candidates = (product(range(p), repeat=n*n) if not trials else
                      (tuple(rng.randrange(p) for _ in range(n*n)) for _ in range(trials)))
        for entries in candidates:
            rows = [entries[i*n:i*n+n] for i in range(n)]
            pairs = list(zip(basis(n), rows))
            test = signed(pairs, p)
            invertible = rank(rows, n, p) == n
            for x in proj(n, p):
                d = size(pairs, x, p)
                assert d == support(rows, x, p)
                bigger = support(rows, x, p, True)
                assert d <= bigger <= size(pairs, x, p, False)
                punctures += int(bigger != d)
                if invertible and p != 2:
                    assert size(test, (0,)+x, p) == d
                count += 1
            if invertible and p != 2:
                for x in product(range(p), repeat=n):
                    assert size(test, (1,)+x, p) == 1
                    mixed += 1
    assert punctures and mixed
    # Characteristic two collapses the signs, and a singular regulator
    # can have mixed exceptions even in characteristic zero.
    assert size(signed([((1,), (1,))], 2), (1, 0), 2) == 1
    assert size(signed([((1,), (0,))], 3), (1, 0), 3) == 2
    e = basis(2)
    swap = list(zip(e, reversed(e)))
    assert size(swap, (1, 1), 2) == 1
    assert size(signed(swap, 2), (0, 1, 1), 2) == 2
    print("Support tests", count, "strict dropped-row gaps", punctures, "mixed", mixed)


def chart_tests():
    # Includes repeated roots, scalar maps, singular maps and eigenvalue one.
    count = square = nonsquare = double = scalar = 0
    for p in (2, 3, 5):
        r, s, t, u = basis(4)
        for a, b, c, d in product(range(p), repeat=4):
            loc = [(r, s), (t, u), (axpy(r, 1, t, p), axpy(s, 1, u, p)),
                   ((1, 0, a, b), (0, 1, c, d))]
            eigen = {}
            for w in proj(2, p):
                for lam in range(p):
                    if ((a-lam)*w[0]+b*w[1]) % p == (c*w[0]+(d-lam)*w[1]) % p == 0:
                        eigen[w] = lam
            disc = ((a-d)**2+4*b*c) % p
            if p != 2:
                if b == c == 0 and a == d:
                    assert len(eigen) == p+1
                    scalar += 1
                elif disc == 0:
                    assert len(eigen) == 1
                    double += 1
                elif any(i*i % p == disc for i in range(p)):
                    assert len(eigen) == 2
                    square += 1
                else:
                    assert not eigen
                    nonsquare += 1
            expected = {w+tuple(t0*h % p for h in w)
                        for w, lam in eigen.items() for t0 in range(1, p)
                        if (1+t0) % p and (1+t0*lam) % p}
            for x in proj(4, p):
                assert size(loc, x, p) == 1 + int(x in expected)
                count += 1
            if p != 2 and disc != 0 and b and (a*d-b*c)*(1-a-d+a*d-b*c) % p:
                assert len(expected) == (p-3)*len(eigen)
                for w, lam in eigen.items():
                    assert w[0] == 1 and (2*b*w[1]+a-d)**2 % p == disc
                    for t0 in (0, p-1, -pow(lam, -1, p)):
                        x = w+tuple(t0*h % p for h in w)
                        assert size(loc, x, p) == 1 and size(loc, x, p, False) >= 2
                    assert size(loc, (0, 0)+w, p) == 1 and size(loc, (0, 0)+w, p, False) >= 2
    assert square and nonsquare and double and scalar
    print("Four-place directions", count, "split, nonsplit, repeated, scalar charts",
          square, nonsquare, double, scalar)


if __name__ == "__main__":
    all_local_tests()
    split_tests()
    chart_tests()
