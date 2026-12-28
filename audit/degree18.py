"""Independent integer verification of the CM field of degree eighteen.

The input consists only of places, generators and polynomial candidates
for the 42 diagonals. The search for the data is unnecessary.
"""
from itertools import combinations
import json
from math import isqrt
from pathlib import Path

from etale import Quotient, conv, reduce_monic
from octic import derivative, det, value

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

HERE = Path(__file__).resolve().parent
F = [1, 5, -10, -20, 15, 21, -7, -8, 1, 1]
A = [0, -2, 4, 4, -1, -1]
PRIMES = [237689, 260983, 319541, 354047, 443347, 468463, 479599]
TYPES = {
    237689: [1, 1, 3, 7, 10, 10, 10],
    260983: [5, 11, 26],
    319541: [1, 3, 15, 23],
    354047: [1, 2, 3, 5, 13, 18],
    443347: [1, 4, 6, 11, 20],
    468463: [1, 8, 9, 10, 14],
    479599: [1, 1, 1, 2, 2, 2, 7, 9, 17]
}


def plus(a, b, sign=1):
    u = a+[0]*max(0, len(b)-len(a))
    for j, v in enumerate(b):
        u[j] += sign*v
    return u


def norm(y):
    m = [reduce_monic([0]*j+y, F) for j in range(9)]
    return det([r+[0]*(9-len(r)) for r in m])


def check_field():
    T = [[2], [0, 1]]
    for _ in range(2, 10):
        T.append(plus([0]+T[-1], T[-2], -1))
    y = [1]
    for u in T[1:]:
        y = plus(y, u)
        assert abs(norm(u)) == 1
    assert y == F
    assert norm(A) == 37 and norm(derivative(F)) == 19**8
    # A is totally positive. Check Sylvester's criterion for Tr(A*x*y).
    def tr(a):
        return sum((reduce_monic([0]*j+a, F)+[0]*9)[j] for j in range(9))

    S = [[tr([0]*(i+j)+A) for i in range(9)] for j in range(9)]
    minors = [det([r[:k] for r in S[:k]]) for k in range(1, 10)]
    assert min(minors) > 0 and minors[-1] == 37*19**8
    paper = (HERE.parent/"paper"/"higher.tex").read_text(encoding="utf8")
    assert all(str(m) in paper for m in minors)
    print("Trace minors", minors)
    return T[1:9]


def splitting():
    bound = PRIMES[-1]
    sieve = bytearray([1])*(bound+1)
    for d in range(2, isqrt(bound)+1):
        if sieve[d]:
            for j in range(d*d, bound+1, d):
                sieve[j] = 0
    good = []
    n = 0
    for p in range(3, bound+1, 2):
        if not sieve[p] or p % 19 not in (1, 18):
            continue
        n += 1
        E = Quotient(p, F)
        if E.power(E.neg(A), (p-1)//2) == [1]:
            good.append(p)
    assert good == PRIMES and n == 4449
    print("Primes congruent to plus or minus one modulo 19", n, "split", good)


def lift(t, w, p, e):
    assert 0 <= t < p and 0 < 2*w < p
    assert value(F, t) % p == (w*w+value(A, t)) % p == 0
    n = p
    for _ in range(1, e):
        t += n*(-(value(F, t)//n)*pow(value(derivative(F), t), -1, p) % p)
        w += n*(-((w*w+value(A, t))//n)*pow(2*w, -1, p) % p)
        n *= p
        assert value(F, t) % n == (w*w+value(A, t)) % n == 0
    return t, w


def regulators(d, units):
    p = d['prime']
    gens = d['generators']
    assert len(gens) == len(d['places']) == len({t for t, w in d['places']}) == 9
    for h, u in gens:
        assert len(u) == 18 and 1 <= h < p
        b, c = u[:9], u[9:]
        assert norm(plus(conv(b, b), conv(A, conv(c, c)))) == p**h

    def fermat(x):
        assert x % p
        return (pow(x, p-1, p*p)-1)//p

    R, U = [], []
    for j, (t, w) in enumerate(d['places']):
        t, w = lift(t, w, p, gens[j][0]+2)
        U.append([fermat(value(u, t)) for u in units])
        row = []
        for i, (h, u) in enumerate(gens):
            b, c = value(u[:9], t), w*value(u[9:], t)
            z, r = divmod(b+c, p**h if i == j else 1)
            assert not r
            row.append((fermat(z)-fermat(b-c))*pow(h, -1, p) % p)
        R.append(row)
    # R_ij uses generator i at embedding j. The loop evaluated by embedding.
    R = [list(r) for r in zip(*R)]
    a, b = det(U[:8]) % p, det(R) % p
    assert a and b
    print(p, "plus minor and minus determinant", a, b)
    return R


def diagrams(d, R):
    p, f, g = d['prime'], d['equation'], d['slopes']
    assert len(f) == 43 and len(g) == 9 and all(len(a) == 42 for a in g)
    assert all(0 <= x < p for x in f+sum(g, []))
    assert g[1] == [0, 1]+[0]*40
    E = Quotient(p, f)
    degrees = E.cycle_type()
    assert degrees == TYPES[p]
    M = [[E.val(u) for u in r] for r in R]
    for i in range(9):
        M[i][i] = E.sub(M[i][i], g[i])
    X = E.frame(M)
    Y = E.frame([list(r) for r in zip(*M)])
    for B in (X, Y):
        a = [1]
        for u, v, w in combinations(B, 3):
            a = E.mul(a, E.det3(u, v, w))
        E.invert(a)
    tensor = [[E.mul(u, v) for u in left for v in right] for left, right in zip(Y, X)]
    normal = E.row_reduce(tensor, 9)
    assert normal == [[E.val(int(i == j)) for i in range(9)] for j in range(9)]
    print(p, "degrees", degrees, "all 42 simple, both sets of 84 minors invertible")
    return X


def verify():
    units = check_field()
    splitting()
    assert list(TYPES) == PRIMES
    for p in TYPES:
        d = json.loads((HERE/"local"/f"{p}.json").read_text(encoding="utf8"))
        assert p == d['prime']
        R = regulators(d, units)
        X = diagrams(d, R)
        if p == 479599:
            roots = [14686, 49583, 98730]
            assert len(set(roots)) == 3 and all(value(d['equation'], t) % p == 0 for t in roots)
            P = [[value(g, t) % p for t in roots for g in r] for r in X]
            a = det(P) % p
            assert a == 156050
            print("Three frame blocks, determinant", a)


if __name__ == "__main__":
    verify()
