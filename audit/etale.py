"""Arithmetic in F_p[t] and its finite quotients. Ascending coefficients."""


def trim(q):
    while q and not q[-1]:
        q.pop()
    return q


def sub(x, y, p):
    h = x+[0]*max(0, len(y)-len(x))
    for i, b in enumerate(y):
        h[i] = (h[i]-b) % p
    return trim(h)


def conv(x, y, p=None):
    if not x or not y:
        return []
    z = [0]*(len(x)+len(y)-1)
    for i, a in enumerate(x):
        if a:
            for j, b in enumerate(y):
                z[i+j] += a*b
    if p is None:
        return z
    return trim([a % p for a in z])


def divide(x, y, p):
    t = pow(y[-1], -1, p)
    q = [0]*max(0, 1+len(x)-len(y))
    a = x[:]
    while len(a) >= len(y):
        i = len(a)-len(y)
        c = q[i] = (a[-1]*t) % p
        for j, b in enumerate(y):
            a[i+j] = (a[i+j]-b*c) % p
        trim(a)
    return q, a


def gcd(a, b, p):
    while b:
        a, b = b, divide(a, b, p)[1]
    if not a:
        return []
    return [x*pow(a[-1], -1, p) % p for x in a]


def reduce_monic(x, modulus):
    assert modulus[-1] == 1
    y = x[:]
    while len(y) >= len(modulus):
        c = y.pop()
        for i, a in enumerate(modulus[:-1], len(y)-len(modulus)+1):
            y[i] -= a*c
    return trim(y)


class Quotient:
    def __init__(self, p, equation):
        self.p = p
        self.f = equation[:]
        assert equation[-1] == 1 and len(equation) > 1

    def val(self, a):
        return [a % self.p] if a % self.p else []

    def sub(self, a, b):
        return sub(a, b, self.p)

    def neg(self, a):
        return self.sub([], a)

    def mul(self, a, b):
        y = reduce_monic(conv(a, b), self.f)
        return trim([x % self.p for x in y])

    def power(self, a, n):
        z = [1]
        for bit in bin(n)[2:]:
            z = self.mul(z, z)
            if bit == '1':
                z = self.mul(z, a)
        return z

    def invert(self, b):
        u, v = self.f, b
        r, t = [], [1]
        while v:
            q, a = divide(u, v, self.p)
            u, v = v, a
            r, t = t, self.sub(r, self.mul(q, t))
        assert len(u) == 1
        z = self.mul(r, [pow(u[0], -1, self.p)])
        assert self.mul(z, b) == [1]
        return z

    def cycle_type(self):
        """x^(p^j)-x counts the roots in the field of size p^j."""
        p, f = self.p, self.f
        assert gcd(f, trim([i*x % p for i, x in enumerate(f)][1:]), p) == [1]
        x = t = [0, 1]
        out = []
        for j in range(1, len(f)):
            t = self.power(t, p)
            total = len(gcd(f, self.sub(t, x), p))-1
            n, u = divmod(total-sum(d for d in out if j % d == 0), j)
            assert n >= 0 and u == 0
            out.extend([j]*n)
            if sum(out) == len(f)-1:
                return out
        raise ArithmeticError("Incomplete factor degrees")

    def row_reduce(self, rows, steps):
        B = [r[:] for r in rows]
        for i in range(steps):
            unit = self.invert(B[i][i])
            B[i] = [self.mul(t, unit) for t in B[i]]
            for j in range(len(B)):
                if i != j and B[j][i]:
                    a = B[j][i]
                    B[j] = [self.sub(t, self.mul(a, b)) for t, b in zip(B[j], B[i])]
        return B

    def frame(self, M):
        B = self.row_reduce(M, 6)
        assert all(not a for r in B[6:] for a in r)
        Z = [[self.neg(a) for a in r[6:]] for r in B[:6]]
        Z += [[self.val(int(i == j)) for j in range(3)] for i in range(3)]
        for r in M:
            for c in zip(*Z):
                s = []
                for x, y in zip(r, c):
                    s = self.sub(s, self.mul(x, y))
                assert not s
        return Z

    def det3(self, u, v, w):
        s = []
        for i in range(3):
            minor = self.sub(self.mul(v[i-1], w[i-2]), self.mul(v[i-2], w[i-1]))
            s = self.sub(s, self.mul(u[i], minor))
        return s
