"""Tests for the two-place obstruction, dual criterion and both closures.

Use the local graph with independent blocks. A negative finite-field test
only checks linear algebra, not nonexistence over a different ground field.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import factorial
from random import Random

from construction import grow, image
from geometry import axpy, basis, dot, ker, proj, rank, rref
from places import signed_cycles, spans

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def types(d, least=1):
    if d == 0:
        yield ()
        return
    for key in range(least, 2*d+1):
        degree = (key+1)//2
        for tail in types(d-degree, key):
            yield ((degree if key % 2 else -degree),)+tail


def blocks(C, R):
    d = sum(map(abs, C))
    ids = basis(d)
    g = len(R)
    local, dual, n = [], [], 0
    for i, t in enumerate(C):
        j = n+abs(t)
        block = [tuple(r[a] for r in R) for a in range(n, j)]
        if t > 0:
            local.append(ids[n:j]+[R[i]])
            block.append(tuple(-u for u in basis(g)[i]))
        else:
            local.append(ids[n:j])
        dual.append(block)
        n = j
    assert n == d
    return local, dual


def combine(v, rows, p):
    return tuple(dot(v, col, p) for col in zip(*rows))


def dual_planes():
    rng = Random(31371)
    good = bad = tests = 0
    p = 29
    for d in range(1, 11):
        for part in types(d):
            C = sorted(part, reverse=True)
            s = len(C)
            g = sum(t > 0 for t in C)
            H = s-g
            R = [tuple(rng.randrange(1, p) for _ in range(d)) for _ in range(g)]
            L, M = blocks(C, R)
            if s == 1 or C[0] > d-2:
                assert g+s <= 4
                # In a two-block decomposition the two kernel lines of a plane
                # would have to be disjoint. Here one local map is injective.
                assert any(rank(A, d, p) == d for A in L)
                bad += 1
                continue
            if d == g and d in (3, 4):
                continue
            if H >= 2:
                Y = []
            elif H == 1:
                Y = ker([A[0] for A in M if len(A) == 1], g, p)[:1]
            else:
                pairs = [A for A in M if len(A) == 2]
                if len(pairs) == g:
                    Y = grow(pairs, g, 2, 1, p)
                elif len(pairs) < 2:
                    if pairs:
                        x = ker(pairs[0], g, p)[0]
                        Y = [x, next(y for y in basis(g) if rank([x, y], g, p) == 2)]
                    else:
                        Y = basis(g)[:2]
                else:
                    Y = grow(pairs, g, 2, 0, p)
            assert rank(Y, g, p) == max(0, g+2-s)
            picks = [ker([image(A, y, p) for y in Y], len(A), p)[0] for A in M]
            columns = [combine(v, A, p) for v, A in zip(picks, M)]
            C0 = ker(list(zip(*columns)), s, p)
            assert len(C0) >= 2
            U = []
            for coeff in C0[:2]:
                u = tuple(a*b % p for i, a in enumerate(coeff) for b in picks[i][:abs(C[i])])
                assert all(image(A, u, p) == tuple(coeff[i]*b % p for b in picks[i])
                           for i, A in enumerate(L))
                U.append(u)
            assert rank(U, d, p) == 2
            missed = 0
            for a, b in proj(2, p):
                x = combine((a, b), U, p)
                dim = d-rank([row for A in L for row in spans(A, x, p)], d, p)
                missed += dim < 2
                tests += 1
            assert missed <= s < p
            good += 1
    print("Dual tests", good, "planes,", tests, "pencil points,", bad, "obstructed types")


def planes(d, p):
    for a, b in combinations(range(d), 2):
        for t in product(range(p), repeat=(d-2-a)+(d-1-b)):
            u = list(basis(d)[a])
            v = list(basis(d)[b])
            src = iter(t)
            for j in range(a+1, d):
                if j != b:
                    u[j] = next(src)
            for j in range(b+1, d):
                v[j] = next(src)
            yield u, v


def small_split():
    rng = Random(5187)
    for d, p in [(3, 3), (4, 3), (4, 5)]:
        pairs = list(combinations(range(d), 2))
        Pl = {rref([[u[i]*v[j]-u[j]*v[i] for i, j in pairs]], len(pairs), p)[0][0]
              for u, v in planes(d, p)}
        if d == 4:
            assert Pl == {x for x in proj(6, p) if not
                          (x[0]*x[5]-x[1]*x[4]+x[2]*x[3]) % p}
        assert len(Pl) == (p**d-1)*(p**(d-1)-1)//((p-1)*(p*p-1))
        result = Counter()
        data = (product((1, -1), repeat=d*(d-1)) if p == 3 else
                (tuple(rng.randrange(1, p) for _ in range(12)) for _ in range(500)))
        for signs in data:
            src = iter(signs)
            R = [[next(src) if j != i else 0 for j in range(d)] for i in range(d)]
            rows = [[(i == a)*R[i][b]-(i == b)*R[i][a] for a, b in pairs] for i in range(d)]
            direct = any(not any(image(rows, w, p)) for w in Pl)
            if d == 3:
                test = (R[0][1]*R[1][2]*R[2][0]-R[0][2]*R[1][0]*R[2][1]) % p == 0
            else:
                Z = ker(rows, 6, p)
                test = False
                for c in proj(len(Z), p):
                    a, b, e, f, r, s = combine(c, Z, p)
                    if not (a*s-b*r+e*f) % p:
                        test = True
                        break
            assert test == direct
            result[test] += 1
        if (d, p) == (4, 3):
            assert result[True] == 4096
        else:
            assert len(result) == 2
        print("Small split", d, "mod", p, "positive", result[True], "negative", result[False])


def few():
    rng = Random(300883)
    forms = 0
    for p in (2, 3, 5):
        for n in (1, 2, 3, 4):
            vectors = list(proj(n, p))
            coeff = (product(range(p), repeat=n*n) if n <= 2 else
                     (tuple(rng.randrange(p) for _ in range(n*n)) for _ in range(100)))
            for a in coeff:
                F = [a[i*n:i*n+n] for i in range(n)]
                symm = all(F[i][j] == F[j][i] for i, j in combinations(range(n), 2))
                test = (n >= 3 or (n == 2 and symm) or
                        any(dot(v, image(F, v, p), p) == 0 for v in vectors))
                direct = any(dot(u, image(F, v, p), p) == dot(v, image(F, u, p), p) == 0
                             for u in vectors for v in vectors)
                assert direct == test
                forms += 1
    print("Transposed bilinear tests", forms)


def counts():
    for d in (5, 6):
        yes = 0
        for t in permutations(range(d)):
            for z in product([-1, 1], repeat=d):
                C = signed_cycles(t, z)
                yes += len(C) > 1 and max(C) <= d-2
        N = factorial(d)*2**d
        assert yes == N-N//d-N//(2*(d-1))
    yes = active = 0
    for a in range(1, 19):
        e = next(i for i in range(1, 10) if pow(a, i, 19) in (1, 18))
        assert e in (1, 3, 9)
        yes += e <= 3
        t = [(j+9//e) % 9 for j in range(9)]
        for z in product([-1, 1], repeat=9):
            C = signed_cycles(t, z)
            assert (len(C) >= 2 and max(C) <= 7) == (e <= 3)
            active += sum(i < 0 for i in C) >= 2
    assert yes == 6 and active == 2*1014
    print("Frobenius counts for 5, 6 and 9 pairs including densities 1/3 and 1014/4608")


def maximum(C):
    h = sum(a < 0 for a in C)
    s = len(C)
    f = [abs(a)-(a < 0) for a in C]
    return max(k for k in range(max(1, h), s+1)
               if sum(min(a, k-h) for a in f) >= k*(k-h))


def supports(C):
    sizes = sorted(Counter(C).items())
    for amounts in product(*(range(n+1) for _, n in sizes)):
        yield tuple(a for (a, _), n in zip(sizes, amounts) for _ in range(n))


def upper():
    profiles = 0
    for d in range(1, 11):
        for C in types(d):
            H = sum(a < 0 for a in C)
            g = len(C)-H
            true_maximum = 0
            for I in supports(C):
                s = len(I)
                h = sum(a < 0 for a in I)
                f = [abs(a)-(a < 0) for a in I]
                for z in range(g-(s-h)+1):
                    for k in range(max(1, h-z), s+1):
                        m = k+z-h
                        if sum(min(a, m) for a in f) < k*m:
                            continue
                        true_maximum = max(true_maximum, k)
                        dim = sum(f)-k*m+k-1
                        if k >= max(1, H):
                            assert dim <= d-1-(k-1)*(k-H)
                        if k <= H:
                            assert len(C)-s-(g-(s-h)-z) >= H-k
                            w = sorted(abs(a)+(a > 0) for a in C)
                            assert dim <= d-1-sum(w[:H-k])
                        profiles += 1
            assert true_maximum == maximum(C)
            # Recover all signs and lengths from the two permutation types.
            full = Counter(i for t in C for i in ((t, t) if t > 0 else (-2*t,)))
            real = Counter(map(abs, C))
            recovered = Counter()
            for i in range(1, d+1):
                pos = (full[i]-(recovered[-(i//2)] if i % 2 == 0 else 0))//2
                recovered[i] = pos
                recovered[-i] = real[i]-pos
            assert sorted(C) == sorted(recovered.elements())
    print("Capacities and closure dimensions on", profiles, "feasible profiles")


def lower():
    rng = Random(784621)
    p = 1000000007
    hits = silent = 0
    for d in range(1, 9):
        for C in types(d):
            C = sorted(C, reverse=True)
            s = len(C)
            g = sum(t > 0 for t in C)
            H = s-g
            R = [tuple(rng.randrange(p) for _ in range(d)) for _ in range(g)]
            L, _ = blocks(C, R)
            for k in range(1, H+1):
                codim = d
                for Z in combinations(range(s), H-k):
                    marked = [r for j in Z for r in L[j]]
                    V = ker(marked, d, p)
                    cost = sum(abs(C[j])+(j < g) for j in Z)
                    assert len(V) == d-cost >= k
                    x = combine([rng.randrange(p) for _ in V], V, p)
                    assert [j for j, A in enumerate(L) if not any(image(A, x, p))] == list(Z)
                    assert all(any(image(L[j][:abs(C[j])], x, p)) for j in range(s) if j not in Z)
                    dim = d-rank([row for A in L for row in spans(A, x, p)], d, p)
                    assert dim == k
                    codim = min(codim, cost)
                    hits += 1
                    silent += any(j < g for j in Z)
                assert codim == sum(sorted(map(len, L))[:H-k])
    print("Low closure component tests", hits, "including", silent, "with a silent split pair")


if __name__ == "__main__":
    counts()
    small_split()
    few()
    dual_planes()
    upper()
    lower()
