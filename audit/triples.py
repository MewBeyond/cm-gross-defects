"""Three-generator layers. Compute weight two and three using presentations.

All 10 wedges and 50 simple tensors are retained for the Smith test.
Independent counts use echelon charts, without extracting the associated
Galois groups from number field software.
"""
from collections import Counter
from itertools import combinations, product
from random import Random

import equivalent as pair
from layers import factors, pencil, valuation
from norms import wedge, restrictions
from octic import det, ident, inverse, mul

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def tensor(v, w):
    return [x*y for x in v for y in w]


def add(v, w):
    return [x+y for x, y in zip(v, w)]


def jacobi():
    b = ident(5)
    return [[sum(a) for a in zip(tensor(x, wedge(y, z)),
                                  tensor(y, wedge(z, x)),
                                  tensor(z, wedge(x, y)))]
            for x, y, z in combinations(b, 3)]


def table(M, H, impose_plane):
    rows = restrictions(M)
    x, y = [[0]+a for a in H]
    if impose_plane:
        rows.append(wedge(x, y))
    relations = [tensor(a, w) for a in ident(5) for w in rows] + jacobi()
    relations += [tensor(a, w) for a in (x, y) for w in ident(10)]
    return rows, relations


def solve(M, q):
    # Choose 01 and 02 as free entries only on the prediction side.
    rows = [row[4:] for row in restrictions(M)[::2]]
    return ident(2) + mul(inverse([row[2:] for row in rows], q),
                          [[-t for t in row[:2]] for row in rows], q)


def predicted(M, H, frames, p, r):
    q = p**r
    ex = wedge([0]+H[0], [0]+H[1])[4:]
    a, b = mul([ex], solve(M, q), q)[0]
    m = min(valuation(t, p, r) for t in (a, b))
    if not frames:
        return ([m] if m else [])+[r], [m, m] if m else []
    images = [mul(H, g, q) for g in frames]
    assert m == min(valuation(det(image), p, r) for image in images)
    return ([m] if m else [])+[r], sorted(x for U in images for x in factors(U, p, r))


def examples(M, frames, p, r, gen):
    q = p**r
    if frames:
        # Standard coordinates for the two projections.
        C = inverse([a+b for a, b in zip(*frames)], q)
        for a in range(r+1):
            for b in range(r+1):
                yield mul([[1, 0, p**a, 0], [0, 1, 0, p**b]], C, q)
                yield mul([[1, 0, 0, p**a], [0, p**b, 1, 0]], C, q)
    else:
        x, y = solve(M, q)[2]
        for j in range(r+1):
            yield [[1, 0, 0, 0], [0, p**j-x, -y, 1]]
    for _ in range(8):
        yield [[1, 0, gen.randrange(q), gen.randrange(q)],
               [0, 1, gen.randrange(q), gen.randrange(q)]]


def smith():
    p = pair.p
    gen = Random(121001)
    cases = set()
    count = 0
    for side, args in enumerate([(pair.T, pair.ALPHA, pair.A_GEN),
                                 (pair.B, pair.BETA, pair.B_GEN)]):
        M = pair.compute(*args, 6)[1]
        frames = pencil(M, p, p**6, side)
        for r in range(1, 7):
            for H in examples(M, frames, p, r, gen):
                assert factors(H, p, 1) == [1, 1]
                U, T = predicted(M, H, frames, p, r)
                for test in (True, False):
                    W, J = table(M, H, test)
                    assert factors(W, p, r) == (U if test else [r, r])
                    assert factors(J, p, r) == T
                    count += 1
                cases.add((side, 2+len(U)+len(T)))
    assert cases == {(0, 3), (0, 6), (1, 3), (1, 4), (1, 5), (1, 6)}
    print("Class-three layers and augmentation through exponent 6:", count,
          "pairs of 10- and 50-column Smith computations")


def plane_counts(p):
    return p*(p+1)*(p*p+1), p*(p-1)*(p*p-1)


def exact(p, r, j):
    return 1 if j == r else (p-1)*p**(r-j-1)


def matrices(p, r, a, b):
    # Smith exponents a <= b of the singular projection.
    if a == r:
        return 1
    if a == b:
        return plane_counts(p)[1]*p**(4*(r-a-1))
    return (p-1)*(p+1)**2*p**(3*(r-a-1))*exact(p, r-a, b-a)


def distribution(p, r, second):
    """Key gives the extra factors beyond the three copies of D_r."""
    f = Counter()
    good = plane_counts(p)[second]
    f[()] = good*p**(4*(r-1))
    if not second:
        for j in range(1, r+1):
            tail = (p*p+1)*p**(4*(r-1)-2*(j-1))
            f[j, j, j] = tail if j == r else tail-tail//(p*p)
    else:
        for a in range(r+1):
            for b in range(max(1, a), r+1):
                f[(a, b) if a else (b,)] += 2*matrices(p, r, a, b)
        for a, b in product(range(1, r+1), repeat=2):
            extras = tuple(sorted((min(a, b), a, b)))
            f[extras] += (p+1)**2*p**(2*(r-1))*exact(p, r, a)*exact(p, r, b)
    assert sum(f.values()) == (p*p+1)*(p*p+p+1)*p**(4*(r-1))
    return f


def at_zero(rows, p):
    # Size of an affine zero fibre in a normalized second row.
    data = [[t % p for t in row] for row in rows]
    free = len(data[0])-1
    rank = 0
    for j in range(1, free+1):
        pivot = next((i for i in range(rank, len(data)) if data[i][j]), None)
        if pivot is None:
            continue
        data[pivot], data[rank] = data[rank], data[pivot]
        k = pow(data[rank][j], -1, p)
        for i in range(rank+1, len(rows)):
            a = data[i][j]*k
            data[i] = [(x-a*y) % p for x, y in zip(data[i], data[rank])]
        rank += 1
    return 0 if any(row[0] for row in data[rank:]) else p**(free-rank)


def over_field(M, p, second):
    columns = list(zip(*solve(M, p)))
    if second:
        columns = [[a+t*b for a, b in zip(*columns)] for t in (66, 71)]
    total = good = both = 0
    for i, j in combinations(range(4), 2):
        slots = [k for k in range(i+1, 4) if k != j]
        for entries in product(range(p), repeat=len(slots)):
            x = ident(4)[i]
            for k, t in zip(slots, entries):
                x[k] = t
            forms = []
            for edge in columns:
                w = [0]*4
                for (s, t), a in zip(combinations(range(4), 2), edge):
                    w[t] += x[s]*a
                    w[s] -= x[t]*a
                forms.append(w[j:])
            all_y = p**(3-j)
            common = at_zero(forms, p)
            both += common
            total += all_y
            if second:
                good += all_y - sum(at_zero([w], p) for w in forms) + common
            else:
                good += all_y-common
    assert total == (p*p+1)*(p*p+p+1)
    assert good == plane_counts(p)[second]
    assert both == ((p+1)**2 if second else p*p+1)
    return total, good, both


def small_lifts():
    # Unique pivot pairs are chosen modulo 5. The pivot block itself
    # stays the identity, leaving four free higher digits per plane.
    p, q = 5, 25
    order = {t: valuation(t, p, 2) for t in range(q)}
    f, g = Counter(), Counter()

    def smith2(a, b, c, d):
        v = min(order[a], order[b], order[c], order[d])
        if v == 2:
            return 2, 2
        return v, order[((a*d-b*c)//p**v) % q]

    for i, j in combinations(range(4), 2):
        x, y = ident(4)[i], ident(4)[j]
        k, l = sorted(set(range(4))-{i, j})
        sets = [range(0, q, p) if col < pivot else range(q)
                for pivot in (i, j) for col in (k, l)]
        for x[k], x[l], y[k], y[l] in product(*sets):
            a = x[0]*y[1]-x[1]*y[0]+x[2]*y[3]-x[3]*y[2]
            b = x[0]*y[2]-x[2]*y[0]+2*(x[1]*y[3]-x[3]*y[1])
            # The Pfaffian of A+tB is 1-2t^2, irreducible modulo 5.
            m = min(order[a % q], order[b % q])
            f[(m,)*3 if m else ()] += 1
            v = smith2(x[0], x[1], y[0], y[1])
            w = smith2(x[2], x[3], y[2], y[3])
            t = min(sum(v), sum(w), 2)
            g[tuple(sorted(i for i in v+w+(t,) if i))] += 1
    assert f == distribution(p, 2, False)
    assert g == distribution(p, 2, True)
    print("All planes over Z/25 in each pencil type:", sum(f.values()),
          "and", sum(g.values()), "in", len(f), "and", len(g), "classes")


def counts():
    p = pair.p
    for t in (5, 7, p):
        for second in (0, 1):
            for r in range(1, 21):
                distribution(t, r, second)
    actual = [over_field(pair.compute(*args, 2)[1], p, i)
              for i, args in enumerate([(pair.T, pair.ALPHA, pair.A_GEN),
                                         (pair.B, pair.BETA, pair.B_GEN)])]
    print("All planes at 101 (total, minimal, both singular):", actual)
    small_lifts()


def dual_basis(rows, p, q):
    # Used only when the residual pivots split off over Z/q.
    a = [[x % q for x in row] for row in rows]
    n = len(a[0])
    pivots = []
    for j in range(n):
        k = len(pivots)
        i = next((l for l in range(k, len(a)) if a[l][j] % p), None)
        if i is None:
            continue
        a[k], a[i] = a[i], a[k]
        inv = pow(a[k][j], -1, q)
        a[k] = [inv*x % q for x in a[k]]
        for l in range(len(a)):
            if l != k:
                a[l] = [(x-a[l][j]*y) % q for x, y in zip(a[l], a[k])]
        pivots.append(j)
    assert not any(any(row) for row in a[len(pivots):])
    vectors = []
    for j in range(n):
        if j not in pivots:
            v = ident(n)[j]
            for k, i in enumerate(pivots):
                v[i] = -a[k][j] % q
            vectors.append(v)
    assert not any(any(row) for row in mul(rows, list(zip(*vectors)), q))
    return list(zip(*vectors))


def acted(M, H, t, p, r, gen):
    # Realize the central correction without diagonalizing the pencil.
    q = p**r
    W = dual_basis(table(M, H, True)[0], p, q)
    bdim = len(W[0])

    def alt(x, y):
        return mul([wedge(x, y)], W, q)[0]

    J = [[sum(a) for a in zip(tensor(x, alt(y, z)), tensor(y, alt(z, x)),
                              tensor(z, alt(x, y)))]
         for x, y, z in combinations(ident(5), 3)]
    J += [tensor([0]+h, w) for h in H for w in ident(bdim)]
    Z = dual_basis(J, p, q)
    assert len(Z[0]) == t

    def act(x, b):
        return mul([tensor(x, b)], Z, q)[0]

    def vec(n):
        return [gen.randrange(q) for _ in range(n)]

    def reduce_vector(x):
        return [i % q for i in x]

    def sub(x, y):
        return [(a-b) % q for a, b in zip(x, y)]

    locals_ = []
    target = []
    for e, row in zip(ident(4), M):
        b, d = vec(bdim), vec(bdim)
        target.append(sub(act([0]+row, b), act([0]+e, d)))
        for s in (1, -1):
            u = ([1]+reduce_vector([s*i for i in e]), b, vec(t))
            v = ([0]+reduce_vector([s*i for i in row]), d, vec(t))
            locals_.append((u, v))
    correction = mul(inverse(M, q), target, q)
    assert mul(M, correction, q) == target
    half, twelfth = pow(2, -1, q), pow(12, -1, q)

    def op(u, v):
        x, b, a = u
        y, d, c = v
        m = alt(x, y)
        e = mul([wedge(x, y)[:4]], correction, q)[0]
        k = add(e, sub(act(x, d), act(y, b)))
        h = act(sub(x, y), m)
        return (reduce_vector(add(x, y)),
                [(s+half*j) % q for s, j in zip(add(b, d), m)],
                [(s+half*j+twelfth*l) % q for s, j, l in zip(add(a, c), k, h)])

    def lift():
        return vec(5), vec(bdim), vec(t)

    def over_H():
        return [0]+mul([vec(2)], H, q)[0], vec(bdim), vec(t)

    def linear(u, v):
        return tuple(reduce_vector(add(x, y)) for x, y in zip(u, v))

    def inv(u):
        return tuple([(-x) % q for x in v] for v in u)

    def comm(u, v):
        return op(op(u, v), inv(op(v, u)))

    zero = [0]*5, [0]*bdim, [0]*t
    for u, v in locals_:
        assert op(u, v) == op(v, u)
    for _ in range(24):
        u, v, w = lift(), lift(), lift()
        assert op(op(u, v), w) == op(u, op(v, w))
        assert op(zero, u) == op(u, zero) == u
        assert op(u, inv(u)) == op(inv(u), u) == zero
        i, j = over_H(), over_H()
        assert op(i, j) == linear(i, j) == op(j, i)
        assert comm(w, comm(u, v)) == ([0]*5, [0]*bdim, act(w[0], alt(u[0], v[0])))
        if _ < 2:
            a, b = zero, u
            for bit in reversed(bin(q)[2:]):
                if bit == "1":
                    a = op(a, b)
                b = op(b, b)
            assert a == zero


def groups():
    p = pair.p
    gen = Random(102309)
    count = 0
    for side, args in enumerate([(pair.T, pair.ALPHA, pair.A_GEN),
                                 (pair.B, pair.BETA, pair.B_GEN)]):
        M = pair.compute(*args, 5)[1]
        frames = pencil(M, p, p**5, side)
        for r in (1, 2, 5):
            q = p**r
            if side:
                C = inverse([a+b for a, b in zip(*frames)], q)
                for i, j, t in [(0, 2, 2), (0, 1, 2)]:
                    acted(M, mul([ident(4)[i], ident(4)[j]], C, q), t, p, r, gen)
                    count += 1
                acted(M, mul([[1, 0, 1, 0], [0, 1, 0, 0]], C, q), 1, p, r, gen)
            else:
                x, y = solve(M, q)[2]
                acted(M, [[1, 0, 0, 0], [0, -x, -y, 1]], 2, p, r, gen)
            count += 1
    print("Equivariant class-three group models:", count,
          "with 8 local pairs each and nonzero third layer")


def cyclic_table(M, xi, p, r, inertia=True):
    """Use H wedge H and every ramification cap N wedge A."""
    q = p**r
    pivot = next(i for i, c in enumerate(xi) if c % p)
    base = ident(5)
    H = [row for i, row in enumerate(base) if i != pivot]
    for row in H:
        row[pivot] = -sum(t*h for t, h in zip(xi, row))*pow(xi[pivot], -1, q) % q
        assert sum(t*h for t, h in zip(xi, row)) % q == 0
    rows = restrictions(M)+[wedge(x, y) for x, y in combinations(H, 2)]
    if inertia:
        for i, e in enumerate(ident(4)):
            for s in (-1, 1):
                u = [1]+[s*t for t in e]
                a = xi[0]+s*xi[i+1]
                order = p**(r-valuation(a, p, r))
                if order < q:
                    rows += [wedge([order*t for t in u], v) for v in ident(5)]
    smith = factors(rows, p, r)
    assert len(smith) <= 1
    return sum(smith)


def order_test(xi, frames, p, r):
    if not frames:
        return 0
    a, *x = xi
    depth = max(min(valuation(x[i]-row[0]*x[0]-row[1]*x[1], p, r)
                    for i, row in enumerate(g)) for g in frames)
    return min(valuation(a, p, r), depth,
               min(r-valuation(a+s*t, p, r) for t in x for s in (-1, 1)))


def cyclic_count(p, r, j):
    d = r-j
    return 2*p**(j-1)*((p+1)*p**(4*d)-8*p**(3*d)+4*p**(3*d-max(0, d+1-j)))


def ordinary():
    p, q = 5, 25
    u = [[1, 0], [0, 1], [1, 1], [1, 2]]
    v = [[1, 0], [0, 1], [1, 2], [2, 1]]
    M = mul([a+[2*x for x in b] for a, b in zip(u, v)],
            inverse([a+b for a, b in zip(u, v)], q), q)
    tables = [Counter(), Counter()]
    for i in range(5):
        for data in product(range(p), repeat=4-i):
            base = [0]*i+[1]+list(data)
            z = cyclic_table(M, base, p, 1)
            assert z == order_test(base, (u, v), p, 1)
            tables[0][z] += 1
            if not cyclic_table(M, base, p, 1, False):
                tables[1][0] += p**4
                continue
            for high in product(range(p), repeat=4):
                digit = list(high)
                digit.insert(i, 0)
                x = [a+p*b for a, b in zip(base, digit)]
                z = cyclic_table(M, x, p, 2)
                assert z == order_test(x, (u, v), p, 2)
                tables[1][z] += 1
    for r, hist in enumerate(tables, 1):
        assert sum(hist.values()) == p**(4*(r-1))*(p**5-1)//(p-1)
        for j in range(1, r+1):
            assert sum(n for m, n in hist.items() if m >= j) == cyclic_count(p, r, j)
    gen = Random(411)
    tests = 0
    p, r = pair.p, 5
    q = p**r
    fst = pair.compute(pair.T, pair.ALPHA, pair.A_GEN, r)[1]
    M = pair.compute(pair.B, pair.BETA, pair.B_GEN, r)[1]
    frames = pencil(M, p, q, True)
    for f in frames:
        for a, b in [(0, 1)]+[(1, t) for t in range(p)]:
            x = [(a*c+b*d) % q for c, d in f]
            response = min(valuation(z, p, r) for z in x)
            assert response == 0
            missing = next((i for i, t in enumerate(x) if not t % p), None)
            for j in range(r+1):
                y = [t+p**j*gen.randrange(p) for t in x] if j else x
                for sign in (-1, 0, 1):
                    if missing is not None:
                        y[missing] = sign*p**j
                    xi = [p**j]+y
                    assert cyclic_table(M, xi, p, r) == order_test(xi, frames, p, r)
                    assert cyclic_table(fst, xi, p, r) == 0
                    tests += 2
    print("Ordinary cyclic commutator quotients:", sum(tables[1].values()),
          "small-model lifts and", tests, "at 101 including zero inertia")


if __name__ == "__main__":
    counts()
    ordinary()
    smith()
    groups()
