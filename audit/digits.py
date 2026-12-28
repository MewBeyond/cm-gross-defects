"""One more p-adic digit for all 294 diagrams at once in each finite algebra.

Start from field and ideal data. Use a high power instead of the one-digit
Fermat quotient. Newton-correct the nine slopes using the old left and
right frames, then solve both normalized frame problems modulo p^2.
"""
from pathlib import Path
import json

from degree18 import A, F, PRIMES
from etale import Quotient, trim
from octic import derivative, value, det

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def local_matrix(d):
    p = d["prime"]
    pairs = d["places"]
    gens = d["generators"]

    def scaled(x):
        # y=x^(p(p-1)) has log(y) = y-1 mod p^4.
        t, r = divmod(pow(x, p*(p-1), p**4)-1, p*p)
        assert r == 0
        return t

    e = 4+max(h for h, _ in gens)
    lifted = []
    for t, w in pairs:
        # Double the working precision at every step.
        n = p
        while n < p**e:
            n *= n
            t = (t-value(F, t)*pow(value(derivative(F), t), -1, n)) % n
            w = (w-(w*w+value(A, t))*pow(2*w, -1, n)) % n
        assert value(F, t) % n == (w*w+value(A, t)) % n == 0
        lifted.append((t, w))

    def entry(g, j, place):
        h, row = g
        t, w = place
        b, c = value(row[:9], t), w*value(row[9:], t)
        unit, rem = divmod(b+c, p**h if j else 1)
        assert rem == 0
        ratio = (unit*pow(b-c, -1, p**4)) % (p**4)
        return (scaled(ratio)*pow(h, -1, p*p)) % (p*p)

    R = [[entry(g, i == j, u) for j, u in enumerate(lifted)] for i, g in enumerate(gens)]
    V = [[t] for t, _ in lifted]
    for row in V:
        a, b = 2, row[0]
        for i in range(7):
            a, b = b, (row[0]*b-a) % (p**4)
            row.append(b)
    plus = det([list(map(scaled, r)) for r in V[:8]]) % p
    minus = det(R) % p
    assert plus and minus
    return plus, minus, R


class Double(Quotient):
    def __init__(self, E):
        self.lower = E
        super().__init__(E.p**2, E.f)

    def residue(self, x):
        return trim([a % self.lower.p for a in x])

    def digit(self, x):
        p = self.lower.p
        assert all(a % p == 0 for a in x)
        return trim([a//p for a in x])

    def invert(self, b):
        u = self.lower.invert(self.residue(b))
        v = self.mul(u, self.sub([2], self.mul(u, b)))
        assert self.mul(v, b) == [1]
        return v


def transpose(M):
    return [list(r) for r in zip(*M, strict=True)]


def diagram(d, R):
    p = d["prime"]
    E = Quotient(p, d["equation"])
    B = Double(E)
    N = [[B.val(v) for v in r] for r in R]
    for i, t in enumerate(d["slopes"]):
        N[i][i] = B.sub(N[i][i], t)
    M = [[B.residue(v) for v in row] for row in N]
    X, Y = E.frame(M), E.frame(transpose(M))

    def product(a, b):
        z = []
        for u, v in zip(a, b, strict=True):
            z = B.sub(z, B.mul(u, v))
        return B.neg(z)

    # The old frames need only be lifts as lists of coefficients.
    # Project the first-order residual to the cokernel.
    residual = [[product(r, c) for c in transpose(X)] for r in N]
    lin = [[E.mul(a, b) for a in u for b in v] for u, v in zip(Y, X, strict=True)]
    rhs = [B.digit(product(r, c)) for r in transpose(Y) for c in transpose(residual)]
    equations = [r+[v] for r, v in zip(transpose(lin), rhs, strict=True)]
    update = [r[-1] for r in E.row_reduce(equations, 9)]
    for i, delta in enumerate(update):
        N[i][i] = B.sub(N[i][i], [p*a for a in delta])
    for mat, first in [(N, X), (transpose(N), Y)]:
        second = B.frame(mat)
        assert [[B.residue(t) for t in row] for row in second] == first
    return update


def verify():
    base = Path(__file__).resolve().parent/"local"
    count = 0
    checksum = 0
    for p in PRIMES:
        d = json.loads((base/f"{p}.json").read_text(encoding="utf8"))
        a, b, R = local_matrix(d)
        assert d["prime"] == p
        update = diagram(d, R)
        count += len(d["equation"])-1
        checksum += sum(sum(x) for x in update)
    print("Both frame equations modulo p squared", count, "digit sum", checksum)


if __name__ == "__main__":
    verify()
