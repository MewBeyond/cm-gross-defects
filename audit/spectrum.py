"""Check marked local charts, tangent coordinates and the square order.

All computations are exact. Finite differences recover derivatives of the
cubic reconstruction. First-order lifts are verified modulo p squared by
evaluating the original equations again. These are finite tests, separate
from the proofs of density, local inversion and dimension.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

from flags import mul, transpose
from geometry import basis, dot, ker, rank, rref, size

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

P = 1000000007


def chart(s, k, z, t, par, p):
    """Pivot columns last, pivot rows last. Pack slope and mark at the end."""
    u, v = s-k, s-t
    it = iter(par)

    def mat(h, w):
        return [[next(it) for _ in range(w)] for _ in range(h)]

    def mm(A, B, cols):
        if not A:
            return []
        if not B:
            return [[0]*cols for _ in A]
        return mul(A, B, p)

    G, C, D = mat(v, u), mat(v, z), mat(z, u)
    B = [list(e) for e in basis(v)]+mat(t, v)
    cols = [list(e) for e in basis(u)]+mat(k, u)
    T = transpose(cols)
    d = mat(1, s)[0]
    mark = [1]+mat(1, k-1)[0]
    assert next(it, None) is None
    A = mm(mm(B, G, u), T, s)
    C, D = mm(B, C, z), mm(D, T, s)
    x = [(-dot(r[u:], mark, p)) % p for r in T]+mark
    for i in range(s):
        A[i][i] = (A[i][i]+d[i]) % p
    return [a for M in [A, C, D] for row in M for a in row]+d+x


def parts(s, z, vals):
    n = s*s+2*s*z
    a, c = s*s, s*(s+z)
    M = [vals[i*s:(i+1)*s]+vals[a+i*z:a+(i+1)*z] for i in range(s)]
    M += [vals[c+i*s:c+(i+1)*s]+[0]*z for i in range(z)]
    return M, vals[n:n+s], vals[n+s:]+[0]*z


def pick(pool, chosen, start, stop, count):
    added = []
    for i in range(start, stop):
        if len(added) == count:
            break
        if rank(chosen+[pool[i]], len(pool[i]), P) > len(chosen):
            chosen.append(pool[i])
            added.append(i)
    assert len(added) == count
    return added


def test(s, k, z, t, rng):
    p = P
    Q = k*(k+z)+t*(t+z-k)
    D = s-Q+k-1
    n = s*s+2*s*z
    m = n+D
    par = [rng.randrange(p) for _ in range(m)]

    def at(a, q=p):
        return chart(s, k, z, t, a, q)

    Y = at(par)
    R, lam, x = parts(s, z, Y)
    assert len(Y) == n+2*s and all(x[:s])
    assert all(dot(r, x, p) == a*b % p for r, a, b in zip(R, lam+[0]*z, x))
    pairs = list(zip(basis(s+z), R))
    assert size(pairs, x, p) == k and size(pairs, x, p, False) == t+z
    # Remove the cubic contribution without using symbolic derivatives.
    jac = []
    for j in range(m):
        def f(i):
            u = par[:]
            u[j] += i
            return at(u)
        jac.append([((8*(a-b)-c+d)*pow(12, -1, p)) % p
                    for a, b, c, d in zip(f(1), f(-1), f(2), f(-2), strict=True)])
    deriv = transpose(jac)
    tangents = ker(deriv[:n], m, p)
    assert len(tangents) == D
    obs = [[dot(a, b, p) for b in tangents] for a in deriv[n:]]
    assert rank(obs[:s], D, p) == s-Q
    assert rank(obs[s:], D, p) == D
    seen = set()
    base = at(par, p*p)
    assert [u % p for u in base] == Y
    for a in range(s-Q+1):
        chosen = []
        S = pick(obs, chosen, 0, s, a)
        X = pick(obs, chosen, s, 2*s, D-a)
        free = [i for i in range(s) if i not in S]
        for b in range(D-a+1):
            for h in range(D-a-b+1):
                c = D-a-b-h
                alpha = s-a
                beta = s-1-b
                gamma = alpha+beta-h
                assert gamma-(s+Q-k) == c
                seen.add((alpha, beta, gamma))
                links = dict(zip(X[b:b+h], free[:h], strict=True))
                assert h == len(links)
                eps = 1

                def select(values):
                    return [((values[i]-eps*values[links[i]]) % (p*p))
                            if i in links else values[i] for i in S+X]

                # The determinant as a polynomial in eps has degree at most h.
                for eps in range(1, h+2):
                    Z = transpose([select(row) for row in transpose(obs)]) if D else []
                    Z = [[u % p for u in row] for row in Z]
                    if rank(Z, D, p) == D:
                        break
                else:
                    raise AssertionError("failed to select independent differentials")
                # Lift a new system of target coordinates by one digit.
                change = [rng.randrange(p) for _ in range(D)]
                Y0 = select(base[n:])
                system, piv = rref([row+[b0] for row, b0 in zip(Z, change)], D, p)
                assert len(piv) == D
                step = [sum(tangents[j][i]*system[j][-1] for j in range(D)) % p
                        for i in range(m)]
                new = at([v+p*dv for v, dv in zip(par, step)], p*p)
                assert new[:n] == base[:n]
                assert select(new[n:]) == [(v+p*dv) % (p*p)
                                            for v, dv in zip(Y0, change)]
                assert all(w % p == v for w, v in zip(new, Y))
    allowed = {(a, b, c) for a in range(Q, s+1) for b in range(Q-k, s)
               for c in range(s+Q-k, a+b+1)}
    assert seen == allowed
    return len(seen), m


def square(k):
    p, d = P, k*k
    # Right and left kernel bases have products with all d exponents.
    U = [[pow(i+1, j, p) for j in range(k)] for i in range(d)]
    V = [[pow(i+1, j*k, p) for j in range(k)] for i in range(d)]
    jac = [[a*b % p for a, b in product(l, r)] for l, r in zip(V, U)]
    assert rank(jac, d, p) == d
    A = mul(transpose(ker(transpose(V), d, p)), ker(transpose(U), d, p), p)
    assert rank(A, d, p) == d-k
    assert not any(map(any, mul(A, U, p)))
    assert not any(map(any, mul(transpose(A), V, p)))
    for i in range(d):
        A[i][i] += i+3
    assert rank(A, d, p) == d
    pairs = list(zip(basis(d), A))
    count = 0
    for j in range(k):
        for S in combinations(range(d), j):
            x = [prod(i-a for a in S) % p for i in range(d)]
            assert {i for i, v in enumerate(x) if not v} == set(S)
            assert size(pairs, x, p) == k-j
            assert size(pairs, x, p, False) == k
            count += 1
    for S in combinations(range(d), k):
        assert rank([U[i] for i in S], k, p) == k
        assert rank([V[i] for i in S], k, p) == k
    return count


def degrees():
    for k in range(1, 9):
        f = prod(Fraction(factorial(i), factorial(k+i)) for i in range(k))
        deg = factorial(k*k)*f
        assert deg.denominator == 1
        for n in [k*k, k*k+1, 5*k*k]:
            g = sum((-1)**j*comb(k*k, j)*prod(Fraction(comb(n-j+i, k), comb(k+i, k))
                                               for i in range(k)) for j in range(k*k+1))
            assert g == deg
        yield int(deg)


def run():
    rng = Random(38211)
    data = [(1, 1, 0, 1), (4, 2, 0, 2), (6, 2, 0, 2), (9, 3, 0, 3),
            (10, 3, 0, 3), (5, 1, 2, 0), (5, 1, 1, 1), (8, 2, 1, 2),
            (8, 2, 1, 1), (9, 1, 1, 2), (9, 2, 2, 0), (10, 2, 2, 1),
            (12, 2, 1, 3)]
    totals = [test(*d, rng) for d in data]
    print("Analytic charts", len(data), "coordinate derivatives", sum(x[1] for x in totals),
          "degree triples and first lifts", sum(x[0] for x in totals))
    b = list(degrees())
    assert b[:5] == [1, 2, 42, 24024, 701149020]
    print("Diagonal projection degrees through corank", len(b), "first five", b[:5])
    print("Square-order vanishing patterns", sum(square(k) for k in (2, 3, 4)))


if __name__ == "__main__":
    run()
