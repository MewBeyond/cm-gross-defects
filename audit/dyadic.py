"""The fields with q=3 and ell=7. Two independent lattice calculations.

Elements have basis t^i, z*t^i for 0 <= i < n. Here t is a real
cyclotomic generator and z^2=z+5. Norms use the full multiplication
matrix. Power tests retain the sign of the global unit.
"""
from itertools import product

from classbound import primes
from geometry import rank
from layers import factors
from octic import det, ident, value

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

F = {1: [0, 1], 2: [-2, 0, 1], 4: [2, 0, -4, 0, 1]}
BETA = {1: [1], 2: [1, 1], 4: [2, 3]}
UNITS = {
    1: [(2, 1)],
    2: [(1, -1, 0, 0), (0, 2, -1, 0), (0, 2, 1, 0)],
    4: [(1, -1, 0, 0, 0, 0, 0, 0), (1, 0, -1, 0, 0, 0, 0, 0),
        (1, -1, -1, 0, 0, 0, 0, 0), (1, 0, 1, 0, -1, 0, 1, 0),
        (2, 0, 0, 0, 1, 0, 0, 0), (1, -2, -1, 0, 0, 0, -1, 0),
        (1, -2, 0, 0, 2, 0, -1, 0)]
}


def mul(n, x, y, modulus=0):
    a, b, c, d = x[:n], x[n:], y[:n], y[n:]
    v, w = [0]*(2*n-1), [0]*(2*n-1)
    for i in range(n):
        for j in range(n):
            v[i+j] += a[i]*c[j]+5*b[i]*d[j]
            w[i+j] += a[i]*d[j]+b[i]*c[j]+b[i]*d[j]
    for i in reversed(range(n-1)):
        for j, coeff in enumerate(F[n][:-1]):
            v[i+j] -= coeff*v[i+n]
            w[i+j] -= coeff*w[i+n]
    ans = tuple(v[:n]+w[:n])
    return tuple(z % modulus for z in ans) if modulus else ans


def certificate(n):
    """All norm signs and all residue signatures through the stated prime."""
    vs = [(-1,)+(0,)*(2*n-1)]+UNITS[n]
    assert len(vs) == 2*n
    for v in vs:
        assert det([list(mul(n, v, e)) for e in ident(2*n)]) == 1
    rows = []
    for p in primes(47)[1:]:
        for a in range(p):
            if value(F[n], a) % p:
                continue
            for z in range(p):
                if (z*z-z-5) % p:
                    continue
                symbols = [pow(value(v[:n], a)+z*value(v[n:], a), (p-1)//2, p)
                           for v in vs]
                assert min(symbols) > 0
                rows.append([int(c != 1) for c in symbols])
        if rank(rows, len(vs), 2) == len(vs):
            assert p == {1: 5, 2: 17, 4: 47}[n]
            return vs
    raise AssertionError("unit tests did not reach full rank")


def power_test(n, vs):
    """Lift a kernel over Z/2^s to level s+1, testing every possible lift."""
    units = {v for v in product(range(4), repeat=2*n) if v[0] % 2 or v[n] % 2}
    assert len(units) == 3*4**(2*n)//4
    one = (1,)+(0,)*(2*n-1)
    ker = [(0,)*(2*n)]
    indices = []
    for s in range(1, 9):
        m = 2**(s+2)
        units = {mul(n, z, z, m) for z in units}
        assert len(units) == 3*2**(4*n-3)
        X = vs[:]
        powers = []
        for _ in range(s):
            powers.append(X)
            X = [mul(n, z, z, m) for z in X]

        def evaluate(a):
            x = one
            for j, b in enumerate(a):
                for k in range(b.bit_length()):
                    if (b >> k) & 1:
                        x = mul(n, x, powers[k][j], m)
            return x

        def extend(a):
            v = evaluate(a)
            for x, u in update:
                if mul(n, v, u, m) in units:
                    yield tuple(h+t for h, t in zip(x, a))

        opts = [range(2 if s == 1 else 1)]+[range(0, 2**s, 2**(s-1))]*(2*n-1)
        update = [(x, evaluate(x)) for x in product(*opts)]
        ker = [b for a in ker for b in extend(a)]
        ind = len(ker).bit_length()-1
        assert len(ker) == 2**ind
        indices.append(ind)
        if s > 1 and indices[-1] == indices[-2]:
            return indices
    raise AssertionError("need more powers")

def log_test(n, vs, precision):
    """Use 3*2^(j+1) times the logarithm and compare generated lattices."""
    j = n.bit_length()-1
    basis = ident(2*n)
    one = tuple(basis[0])
    pi = tuple(2*x for x in one) if n == 1 else tuple(basis[1])
    local, w = [], one
    for _ in range(1, 2*n):
        w = mul(n, pi, w)
        for u in (w, mul(n, w, basis[n])):
            local.append(tuple(a+b for a, b in zip(one, u)))
    # 1+4O contributes 2^(j+3) O after scaling.
    scale = 2**(j+3)
    P = [[scale*x for x in row] for row in basis]

    def log(x):
        modulus = 2**(2*precision)
        y = mul(n, x, mul(n, x, x, modulus), modulus)
        for i in range(j+1+precision):
            y = mul(n, y, y, modulus)
            if i == j:
                assert all((a-b) % 4 == 0 for a, b in zip(y, one))
        assert all((a-b) % 2**precision == 0 for a, b in zip(y, one))
        return [(a-b)//2**precision for a, b in zip(y, one)]

    P.extend(log(x) for x in local)
    E = [log(x) for x in vs]
    length = sum(factors(P, 2, precision))
    assert length == sum(factors(P+E, 2, precision))
    indices = []
    for s in range(1, 9):
        assert j+3+s < precision
        both = E+[[2**s*x for x in y] for y in P]
        # Subtract s for the single free factor.
        indices.append(sum(factors(both, 2, precision))-length-s)
        if s > 1 and indices[-1] == indices[-2]:
            return indices
    raise AssertionError("need more logarithmic precision")


def minus_unit_test():
    """Totally real cyclotomic units of norm -1, via the negative intervals."""
    trials = 0
    for j in range(1, 14):
        n = 2**j
        negative = sum(3*a > 4*n for a in range(1, 2*n, 2))
        assert negative == (n-(-1)**j)//3 and negative % 2
        for ell in primes(300):
            if ell % 8 != 7:
                continue
            for q in (3, 11, 19, 43):
                assert (q*ell) % 8 == 5
                assert pow(-q, n, 4*n) == 1 and pow(-q, n//2, 4*n) != 1
            m = ((ell+1) & -(ell+1))//4
            k = n//min(m, n)
            assert pow(-ell, k, 4*n) == 1
            assert k == 1 or pow(-ell, k//2, 4*n) != 1
            trials += 1
    print("Dyadic splitting and norm signs", trials)


def main():
    minus_unit_test()
    for n in (1, 2, 4):
        vs = certificate(n)
        indices = power_test(n, vs)
        assert indices == log_test(n, vs, 18) == log_test(n, vs, 23)
        assert indices == [sum(min(s, b) for b in BETA[n])
                           for s in range(1, 2+max(BETA[n]))]
        print("Ground degree", 2*n, "unit rank", len(vs)-1,
              "log sizes", indices, "torsion exponents", BETA[n])


if __name__ == "__main__":
    main()
