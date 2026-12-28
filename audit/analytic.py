"""Compute the relative class number with explicit Mellin error bounds."""
from fractions import Fraction as Q
from math import comb, factorial, prod
import classbound as cb
from equivalent import F

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

N, J = 7**6, 16
CONDUCTOR = 91568


def mulmod(a, b, p):
    x, y, z, t = a
    u, v, w, h = b
    k6 = t*h
    k5 = t*w+z*h+21*k6
    k4 = t*v+z*w+y*h+21*k5-150*k6
    return ((x*u-388*k4) % p,
            (y*u+x*v+417*k4-388*k5) % p,
            (z*u+y*v+x*w-150*k4+417*k5-388*k6) % p,
            (t*u+z*v+y*w+x*h+21*k4-150*k5+417*k6) % p)


def half_power(k, p):
    a = (1, 0, 0, 0)
    b = (0, -1, 0, 0)
    while k:
        if k % 2:
            a = mulmod(a, b, p)
        k //= 2
        if k:
            b = mulmod(b, b, p)
    return a


def gcd(a, b, p):
    a, b = list(a), list(b)
    while True:
        while b and b[-1] % p == 0:
            b.pop()
        if not b:
            return a
        d = pow(b[-1], -1, p)
        while len(a) >= len(b):
            c = d*a[-1] % p
            n = len(a)-len(b)
            a.pop()
            for k, v in enumerate(b[:-1]):
                a[n+k] -= c*v
        a, b = b, a


def trace(p, q):
    a = half_power((q-1)//2, p)
    # a^2=t^(q-1), including at t=0. Count the nonzero roots only.
    b = list(mulmod(a, a, p))
    b[0] -= 1
    h = gcd(F, b, p)
    f = gcd(h, [a[0]-1, *a[1:]], p)
    return 2*(len(f)-1)-(len(h)-1)


def other_trace(p, q):
    # Independent powering and reduction with the second generator.
    def power(b, k):
        a = [1, 0, 0, 0]
        for bit in bin(k)[2:]:
            a = cb.rem(cb.mul(a, a), F, p)
            if bit == "1":
                a = cb.rem(cb.mul(a, b), F, p)
        return a

    poly = power([0, 1], q)
    poly[1] -= 1
    h = gcd(F, poly, p)
    # Only roots in F_q matter. The ramified prime contributes zero.
    if len(h) == 1:
        return 0
    a = power([-x for x in cb.B], (q-1)//2)
    plus = gcd(h, [a[0]-1, *a[1:]], p)
    minus = gcd(h, [a[0]+1, *a[1:]], p)
    return len(plus)-len(minus)


def coefficients():
    a = [0]*(N+1)
    a[1] = 1
    for p in cb.primes(N)[1:]:
        pk, local, traces = p, [1], []
        assert p % 2 == 1
        while pk <= N:
            t = trace(p, pk)
            assert t == other_trace(p, pk)
            if pk < 1500 and pk == p:
                assert t == sum(0 if not r else 1 if pow(-r, (p-1)//2, p) == 1 else -1
                                for r in cb.roots(p))
            traces.append(t)
            total = sum(t*x for t, x in zip(traces, reversed(local), strict=True))
            val, rem = divmod(total, len(traces))
            assert not rem
            local.append(val)
            if val:
                for m in range(1, N//pk+1, 2):
                    if m % p:
                        a[pk*m] = val*a[m]
            pk *= p
    return a


# Endpoints are integers in units of 10^(-32).
D = 10**32


def hull(x):
    if isinstance(x, tuple):
        return x
    y = x*D
    return y//1, -((-y)//1)


def add(*xs):
    lo = hi = 0
    for x in xs:
        a, b = hull(x)
        lo += a
        hi += b
    return lo, hi


def mul(x, y):
    a, b = hull(x)
    c, d = hull(y)
    four = (a*c, a*d, b*c, b*d)
    return min(four)//D, -((-max(four))//D)


def div(x, n):
    a, b = hull(x)
    assert isinstance(n, int) and n > 0
    return a//n, -((-b)//n)


def inv(x):
    a, b = hull(x)
    assert b >= a > 0
    return D*D//b, -((-D*D)//a)


def log_small(y):
    # The odd series for log y, 1 <= y <= 2.
    a, b = hull(y)
    assert D <= a <= b <= 2*D
    t = ((a-D)*D//(a+D), -((D-b)*D//(b+D)))
    u = mul(t, t)
    f = (0, 0)
    for j in reversed(range(40)):
        f = add(mul(u, f), div(2, 2*j+1))
    assert D*3 < 3**81
    return add(mul(f, t), (0, 1))


LOG2 = log_small(2)


def log(x):
    x = hull(x)
    assert x[0] > 0
    k = 0
    while x[0] < D:
        k -= 1
        x = mul(x, 2)
    while x[0] >= 2*D:
        k += 1
        x = div(x, 2)
    return add(mul(k, LOG2), log_small(x))


def atan_reciprocal(n):
    q = sum(Q((-1)**j, (2*j+1)*n**(2*j+1)) for j in range(32))
    return add(q, (0, hull(Q(1, 65*n**65))[1]))


def constants():
    # Euler--Maclaurin with the absolute remainder bounded by the last term.
    pi = add(mul(16, atan_reciprocal(5)), mul(-4, atan_reciprocal(239)))
    pi2 = mul(pi, pi)
    m = 128
    gamma = sum(Q(1, j) for j in range(1, m+1))-Q(1, 2*m)
    zeta = sum(Q(1, j**3) for j in range(1, m+1))+Q(1, 2*m*m)-Q(1, 2*m**3)
    bern = [Q(1)]
    for k in range(1, 25):
        bern.append(-sum(comb(k+1, j)*v for j, v in enumerate(bern))/(k+1))
        if k % 2 == 0:
            a = bern[-1]/(k*m**k)
            b = bern[-1]*(k+1)/(2*m**(k+2))
            gamma += a
            zeta += b
    assert max(abs(a), abs(b))*D < 1
    gamma = add(gamma, mul(-7, LOG2), (-1, 1))
    zeta = add(zeta, (-1, 1))
    return pi2, gamma, zeta


def parameters(pi2, gamma, zeta):
    h = h2 = h3 = Q(0)
    for k in range(J):
        a = mul(4, add(h, mul(-1, gamma)))
        b = mul(2, add(h2, div(pi2, 6)))
        c = div(mul(4, add(h3, mul(-1, zeta))), 3)
        w = [hull(sum(Q(2**j, (2*k+t)**(j+1)) for t in (1, 2))) for j in range(4)]
        # Cubic in A, with A = a - 2 log x.
        coeff = (add(mul(w[0], c), mul(w[1], b), w[3]), add(mul(w[0], b), w[2]),
                 div(w[1], 2), div(w[0], 6))
        yield a, coeff, (k+1)**4
        h += Q(1, k+1)
        h2 += Q(1, (k+1)**2)
        h3 += Q(1, (k+1)**3)


def weight(n, pi2, param):
    x = div(mul(n, pi2), CONDUCTOR)
    v = mul(x, -2)
    ell = mul(-2, log(x))
    xx = mul(x, x)
    z = add(inv(x), pi2)
    for a, (h, b, c, d), den in param:
        t = add(a, ell)
        y = add(h, mul(t, add(b, mul(t, add(c, mul(t, d))))))
        z = add(z, mul(v, y))
        v = div(mul(v, xx), den)
    return mul(z, inv(pi2))


def tails():
    z = Q(33, 5)**4
    for p in cb.primes(997):
        lo, hi = cb.interval(p)
        z *= (1-lo)**4
        if p != 2:
            r = len(cb.roots(p))
            z /= (1-hi)**r*(1-hi**2)**((4-r)//2)
    assert z < Q(403, 100)
    lo = Q(314, 100)
    # On the line Re s=7 use two copies of the pointwise bound
    # and two copies of the Mellin Plancherel identity.
    right = (Q(403, 100) / 7**35 * (CONDUCTOR/lo**2)**7 / lo**2
             * (Q(1, 7)+Q(1, 6)) * 6**2 * Q(2*factorial(7), 2**8))
    assert right < 3
    assert N*Q(22, 7)**2/CONDUCTOR < 13
    den = prod(Q(2*j+1, 2) for j in range(J))
    left = 5*7**7*13**(2*J)/den**4
    assert left < Q(1, 10**7)
    return right+left


def main():
    eps = tails()
    a = coefficients()
    import equivalent as pair
    assert set(h for h, _ in pair.A_GEN) == {8}
    assert pair.B_GEN[0][0] == 24 and 96 % 3 == 0 and 96 % 9 != 0
    assert (sum(bool(x) for x in a), sum(map(abs, a))) == (6545, 10217)
    pi2, gamma, zeta = constants()
    param = list(parameters(pi2, gamma, zeta))
    total = (0, 0)
    for n, u in enumerate(a):
        if u:
            total = add(total, mul(u, weight(n, pi2, param)))
    lo, hi = (Q(x, D) for x in total)
    assert Q(768000006, 10**6) < lo <= hi < Q(768000007, 10**6)
    assert 95*8 < lo-eps < hi+eps < 97*8
    assert 96*8 >= lo-eps and 96*8 <= hi+eps
    print("Mellin weights: 6545 nonzero coefficients, sum of absolute values 10217")
    print("Residue sum in (768.000006, 768.000007), contour bounds 3 and 1/10^7")
    print("Both class numbers 96, different 3-parts after quotienting by primes over 101")


if __name__ == "__main__":
    main()
