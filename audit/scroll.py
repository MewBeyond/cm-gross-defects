"""Check the scroll and the exact cyclic layer formula.

Tests:
* independent saturation of the projective incidence over F_17,
* Smith elimination in six variables on lifts of every residue point,
* literal local spans in nonfields and an independent sum by depth,
* parameter bookkeeping for rational subspaces.
"""
from functools import lru_cache
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd
from random import Random

import decic as C
from decic import D, O, I

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def projective(p, d):
    for i in range(d):
        for t in product(range(p), repeat=d-1-i):
            yield [0]*i+[1]+list(t)


def formula(p, N, b, r, m, eta):
    assert 1 <= m <= r
    L = r-m
    z = Q(1, p)
    P = (p-1)*sum(z**((2+eta)*e) for e in range(1, L+1))
    T = (p-1)**2*sum(z**(2*(e+f)+eta*max(e, f)) for e, f in
                     product(range(1, L+1), repeat=2))
    J = (p-1)*sum(z**(3*e)*(p+(p-1)*min(e-1, m-2)
                      + (e >= m)*(p-2+2*(p-1)*sum(z**(2*j) for j in range(1, L-e+1))))
                  for e in range(1, L+1))
    count = p**(2*(r-1)+(2+eta)*L)*((p-4)*N+10+(5*N-20)*P+10*T+2*eta*b*(J-P))
    assert count == int(count)
    return (P, T, J if eta else P), int(count)


def horizontal(p, r, m):
    """Count triples (t+a, t-a, u), weighted by the number of possible z.

    First sort by the two valuations, then by the valuation of the
    difference. This does not use the summation in the article.
    """
    L = r-m
    n = 0

    def at(d):
        return (p-1)*p**(r-1-d) if d < r else 1

    for a, b in product(range(1, L+1), repeat=2):
        for j in range(m, r+1):
            if a != b:
                pairs = at(a)*at(b)*int(j == min(a, b))
            elif j > a:
                pairs = at(a)*at(j)
            elif j == a:
                pairs = at(a)*(p-2)*p**(r-1-a)
            else:
                continue
            u = p**(r-max(1, m+min(a, b)-j))
            n += pairs*u*p**(L-max(a, b))
    return Q(n, p**(2*(r-1)+2*L))


def literal(p, r, m, eta):
    mod = p**r
    a_list = range(0, mod, p**m) if eta else [0]
    t_list = range(0, mod, p)
    z_list = range(0, mod, p**m)

    @lru_cache(None)
    def span(v, w):
        return any(w*k % mod == 0 and v*k % mod == p**(r-m) for k in range(mod))

    def both(v1, w1, v2, w2):
        return span(v1 % mod, w1 % mod) and span(v2 % mod, w2 % mod)

    regular = []
    h = 0
    for a in a_list:
        k = 0
        for t, z in product(t_list, z_list):
            k += both(t, z+a, t, z-a)
            for u in t_list:
                h += both(t+a, z-u*a, t-a, z+u*a)
        regular.append(Q(k, len(t_list)*len(z_list)))
    return (sum(regular)/len(a_list), sum(x*x for x in regular)/len(a_list),
            Q(h, len(a_list)*len(t_list)**2*len(z_list)))


def mass():
    n = 0
    for p, t in ((3, 4), (5, 3), (7, 2)):
        for r in range(1, t+1):
            for m, eta in product(range(1, r+1), range(2)):
                direct = literal(p, r, m, eta)
                assert direct == formula(p, 18, 2, r, m, eta)[0]
                n += 1
    print("Two simultaneous local spans", n)
    k = 0
    for p, N, b in [(17, 18, 2), (617, 573, 3), (2663, 2678, 1), (64439, 64286, 2)]:
        for r, eta in product(range(1, 14), range(2)):
            prev = p**((4+eta)*(r-1))*sum(p**j for j in range(5+eta))
            for m in range(1, r+1):
                (P, T, J), count = formula(p, N, b, r, m, eta)
                assert 0 < count < prev
                prev = count
                if eta:
                    assert J == horizontal(p, r, m)
                    if (r, m) == (2, 1):
                        assert J-P == Q((p-1)*(p-2), p**3)
                k += 1
            assert prev == p**(2*(r-1))*((p-4)*N+10)
            if p == 617:
                assert prev == p**(2*(r-1))*351259
    print("Rational mass comparisons", k)


def valuation(n, p, r):
    if not n:
        return r
    e = 0
    while e < r and n % p == 0:
        n //= p
        e += 1
    return e


def smith(p, r, A):
    """Exponent indices of all nontrivial kernel factors."""
    out = []
    d = len(A[0])
    q = p**r
    A = [[x % q for x in row] for row in A]
    for s in range(d):
        if not A:
            return out + [r]*(d-s)
        v, i, j = min((valuation(z, p, r), i, j) for i, row in enumerate(A)
                      for j, z in enumerate(row))
        if v:
            out.append(v)
        a = A.pop(i)
        h = p**v
        if h == q:
            return out + [r]*(d-1-s)
        u = pow(a[j]//h, -1, q)
        b = [z*u % q for z in a]
        assert b[j] == h
        A = [[(z-row[j]//h*t) % q for k, (z, t) in enumerate(zip(row, b)) if k != j]
             for row in A]
    return out


def direct_group(p, r, M, a, x):
    q = p**r
    equations = []
    for i in I:
        t = sum(g*h for g, h in zip(M[i], x))
        for s in (-1, 1):
            A = [1]+[s*int(k == i) for k in I]
            B = [0]+[s*z for z in M[i]]
            u, v = (a+s*x[i]) % q, s*t % q
            h = gcd(u, v, q)
            if h > 1:
                equations.extend([[w*(q//h) for w in row] for row in [A, B]])
            if h < q:
                equations.append([(v//h)*g-(u//h)*k for g, k in zip(A, B)])
    A = smith(p, r, equations)
    A.remove(r)
    assert len(A) < 2
    return sum(A)


def local_group(p, r, M, a, x):
    """Eliminate on one fixed minor, then measure extra depths."""
    q = p**r
    y = [sum(j*k for j, k in zip(row, x)) for row in M]
    mat = [[x[i]*z-int(i == j)*y[i] for j, z in enumerate(row)] for i, row in enumerate(M)]
    l = next(i for i in I if x[i] % p)
    avail = [i for i in I if i != l]
    piv = D.rowreduce(D.tr(mat))[1]
    if len(piv) == 4:
        return 0
    assert len(piv) == 3
    C0 = [[mat[i][j] for j in avail] for i in piv]
    z = [(-1)**k * O.det([row[:k]+row[k+1:] for row in C0]) for k in range(4)]
    z.insert(l, 0)
    t = [sum(a*b for a, b in zip(row, z)) for row in M]
    assert any(g % p for g in z)
    length = valuation(a, p, r)
    for i in I:
        length = min(length, valuation(x[i]*t[i]-y[i]*z[i], p, r))
        if x[i] % p or y[i] % p:
            continue
        if t[i] % p:
            e = valuation(y[i], p, r)
            w = x[i]-y[i]*z[i]*pow(t[i], -1, q)
            length = min(length, valuation(w, p, r)-e, valuation(a, p, r)-e)
        else:
            u = t[i]*pow(z[i], -1, q)
            for s in (-1, 1):
                e = valuation(x[i]+s*a, p, r)
                length = min(length, valuation(y[i]-u*(x[i]+s*a), p, r)-e)
    return max(0, length)

def lift_flag(p, r, M, x, y, rnd):
    """Lift a basis of a ruling using the five Pluecker equations."""
    def dot(a, b):
        return sum(u*v for u, v in zip(a, b))

    x, y = x[:], y[:]
    J = D.tr([[-t for t in z] for z in C.wedge(M, y)])
    J += D.tr(C.wedge(M, x))
    piv = D.rowreduce(J)[1]
    assert len(piv) == 5
    A = [row+[0] for row in D.tr(J)]
    H = D.kernel(A)
    assert len(H) == 6
    for j in range(1, r):
        h = p**j
        b = [y[i]*dot(M[i], x)-x[i]*dot(M[i], y) for i in I]
        assert all(t % h == 0 for t in b)
        L = [row[:-1]+[t//h] for row, t in zip(A, b)]
        P, cols = D.rowreduce(L, 10)
        assert len(cols) == 5
        v = [rnd.randrange(p) for _ in range(10)]
        for k in cols:
            v[k] = 0
        for k, row in zip(cols, P):
            v[k] = (row[-1]-dot(row, v)) % p
        x = [a+h*c for a, c in zip(x, v[:5])]
        y = [a+h*c for a, c in zip(y, v[5:])]
    assert all((y[i]*dot(M[i], x)-x[i]*dot(M[i], y)) % (p**r) == 0 for i in I)
    return x


def surface():
    # A separate finite matrix with good reduction and both kinds of
    # distinguished image lines. No number field is needed here.
    p = D.p = 17
    M = [[9, 7, 16, 10, 16], [4, 3, 0, 3, 16], [16, 2, 13, 14, 10],
         [7, 10, 12, 5, 0], [7, 0, 5, 5, 14]]
    C.sections(M)
    C.disjoint(M)
    for i in I:
        assert C.count(M, i) == 18
    assert C.labels(M)[0] == 4 and C.labels(D.solve(M, D.eye(5)))[0] == 20
    points, rulings = [], set()
    counts = [0]*3
    horizontal = vertical = 0
    for x in projective(p, 5):
        H = C.wedge(M, x)
        K = D.kernel(H)
        if len(K) == 1:
            continue
        assert len(K) == 2
        rulings.add(tuple(sum(D.rowreduce(K)[0], [])))
        y = next(t for t in K if C.det2([t[0], x[0]], [t[1], x[1]]) or
                 any((x[i]*t[j]-x[j]*t[i]) % p for i, j in combinations(I, 2)))
        z = D.mv(M, x)
        Y = D.mv(M, y)
        bad = [i for i in I if x[i] == z[i] == 0]
        counts[len(bad)] += 1
        horizontal += sum(Y[i] == 0 for i in bad)
        vertical += not bad and 0 in x
        assert direct_group(p, 1, M, 0, x) == int(not bad)
        points.append((x, y))
    assert counts == [244, 70, 10] and len(rulings) == 18
    assert (vertical, horizontal) == (26, 4)
    print("Projective space over F17", sum(p**i for i in I), len(rulings), counts,
          vertical, horizontal)
    rnd = Random(1451)
    trials = 0
    hist = [0]*7
    for x0, y0 in points:
        for r in (2, 3, 6):
            q = p**r
            lift = lift_flag(p, r, M, x0, y0, rnd)
            for i in range(4):
                j = rnd.randrange(1, r+1) if i % 2 else r
                x = [(g+p**j*rnd.randrange(q)) % q for g in lift]
                a = 0 if i < 2 else rnd.randrange(q)*p**rnd.randrange(r+1) % q
                f = direct_group(p, r, M, a, x)
                assert f == local_group(p, r, M, a, x)
                hist[f] += 1
                trials += 1
    assert min(hist)
    print("Smith elimination on lifts", trials, hist)


def off_space():
    rnd = Random(532)
    n = 0
    for _ in range(50000):
        s, z = rnd.randrange(1, 100), rnd.randrange(40)
        k = rnd.randrange(1, s+1)
        w = rnd.randrange(max(z, k), s+z+1)
        j = rnd.randrange(1, k+1)
        h = k-j
        l = rnd.randrange(h, w-j+1)
        a = w-l
        u = rnd.randrange(h, min(s-j, s+z-a)+1)
        v = rnd.randrange(max(u, l), s+z-a+1)
        c = rnd.randrange(s+1)
        first = h*(u-h)+(l-h)*(v-l)-l*s+c-h*z
        second = (j-1)*(s-k)+(a-j)*(s+z-w)
        third = a*s-(s-c)+j*z
        b = k*(k+z)+(w-z)*(w-k)-k
        assert third-first-second == b+h*(s-u-j)+(l-h)*(s+z-v-a) >= b
        n += 1
    print("Known and unknown flag dimensions", n)


if __name__ == "__main__":
    off_space()
    mass()
    surface()
