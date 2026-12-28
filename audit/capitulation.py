"""Power maps and transfer in the residual-line criterion.

Use independent finite semidirect products and explicit action matrices.
No division by p is used in a residue ring.
"""
from math import comb
from itertools import product
from random import Random

from degree18 import PRIMES
from octic import ident, mul

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def add(X, Y, m):
    return [[(a+b) % m for a, b in zip(u, v)] for u, v in zip(X, Y)]


def exp_sum(T, n, m):
    # Compose (power, sum of lower powers) pairs by repeated squaring.
    I = ident(len(T))
    A, B = I, [[0]*len(T) for _ in T]
    U, V = T, I
    while n:
        if n & 1:
            B = add(B, mul(A, V, m), m)
            A = mul(A, U, m)
        U, V = mul(U, U, m), add(V, mul(U, V, m), m)
        n //= 2
    return A, B


def transfers():
    rng = Random(1441)
    lengths = [(r, s) for r in range(1, 8) for s in range(r, 12)]
    trials = short = 0
    for p in [3, 5, 7, 101]+PRIMES:
        b = 7 if p in PRIMES else min(4, p-1)
        for r, s in lengths:
            m = p**s
            step = p**(s-r)
            T = ident(b)
            # A nontrivial action on a free module of rank b modulo p^s.
            U = [[rng.randrange(m) if j > i else int(i == j) for j in range(b)]
                 for i in range(b)]
            for z in (1, 2, 5):
                V, _ = exp_sum(U, z*p**r, m)
                _, W = exp_sum(V, step, m)
                assert W == [[step*a % m for a in row] for row in ident(b)]
                T = mul(T, W, m)
            assert T == [[pow(step, 3, m)*a % m for a in row] for row in ident(b)]
            assert (T[0][0] == 0) == (2*s >= 3*r) == (s >= (3*r+1)//2)
            assert not T[0][0]*p**r % m
            # A cyclic factor of Y of order p^j at both levels, truncated
            # by their exponents. Check that changing an input lift is harmless.
            for j in range(1, s+2):
                a, c = min(r, j), min(s, j)
                t = T[0][0] % p**c
                assert t*p**a % p**c == 0
                assert (t == 0) == (c <= 3*(s-r))
                if t:
                    assert t == p**(3*(s-r))
                short += 1
            trials += 1
    print("Trace products", trials, "cyclic factors including torsion", short)


# The finite group (Z/q)^b semidirect Z/q, with action the Jordan block.
# Its derived group is contained in the first b-1 coordinates.
def act(i, a, q):
    return tuple(sum(comb(i, j-k)*a[j] for j in range(k, len(a))) % q
                 for k in range(len(a)))


def compose(g, h, q):
    a, i = g
    b, j = h
    return tuple((u+v) % q for u, v in zip(a, act(i, b, q))), (i+j) % q


def power(g, n, q):
    a = ((0,)*len(g[0]), 0)
    while n:
        if n & 1:
            a = compose(a, g, q)
        g = compose(g, g, q)
        n //= 2
    return a


def inv(g, q):
    x, i = g
    return act((-i) % q, [-a for a in x], q), (-i) % q


def error(g, h, n, q):
    # Compute both sides of the commutator expansion independently.
    x, y = compose(h, g, q), compose(g, h, q)
    w, z = compose(x, inv(y, q), q)
    assert z == 0 and w[-1] == 0
    gn, hn = power(g, n, q), power(h, n, q)
    dif, z = compose(power(y, n, q), inv(compose(gn, hn, q), q), q)
    assert z == 0 and dif[-1] == 0
    assert all(not a % n for a in dif)
    if n <= 49:
        acc = [0]*len(w)
        for i in range(n):
            for j in range(i):
                term = act((i*g[1]+j*h[1]) % q, w, q)
                acc = [(a+b) % q for a, b in zip(acc, term)]
        assert tuple(acc) == dif


def groups():
    rng = Random(820312)
    tests = 0
    for p in (3, 5, 7, 11):
        for b in range(2, min(p, 9)):
            for r in range(1, 4):
                n, q = p**r, p**(r+1)
                for _ in range(12):
                    g, h = [(tuple(rng.randrange(q) for j in range(b)), rng.randrange(q))
                            for i in range(2)]
                    error(g, h, n, q)
                    assert power(g, q, q) == ((0,)*b, 0)
                    tests += 1
                # At the smaller modulus all generators have order dividing n.
                for a in range(b):
                    x = (tuple(int(j == a) for j in range(b)), 1)
                    assert power(x, n, n) == ((0,)*b, 0)
    # Exhaust the power subgroups of two small examples. The full kernel
    # here is the translation group. The action quotient has been truncated.
    for p, b in [(3, 2), (5, 2)]:
        q = p*p
        group = [(a, i) for a in product(range(q), repeat=b) for i in range(q)]
        S = {power(g, p, q) for g in group}
        assert len(S) == p**(b+1)
        assert {a for a, i in S if i == 0} == set(product(range(0, q, p), repeat=b))
        assert all(compose(x, y, q) in S for x in S for y in S)
    # At class p the claimed generator implication can fail.
    for p in (3, 5, 7, 11):
        g, h = ((0,)*p, 1), ((0,)*(p-1)+(1,), 0)
        assert power(g, p, p) == power(h, p, p) == ((0,)*p, 0)
        assert power(compose(g, h, p), p, p) == ((1,)+(0,)*(p-1), 0)
    print("Noncommutative errors", tests, "two power subgroups and four boundary examples")


if __name__ == "__main__":
    groups()
    transfers()
