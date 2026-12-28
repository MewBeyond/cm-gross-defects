"""Two prescribed ranks with a common missing diagonal.

Adapted bases give a concrete model over any field. The code obtains
the corrections by ordinary row reduction in the original coordinates,
without using the inverse formulas for the linearized equations.
"""
from itertools import product
from random import Random

from geometry import basis, rref, rank

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def transpose(M):
    return list(map(list, zip(*M, strict=True)))


def mul(M, N, p):
    assert len(M[0]) == len(N)
    B = transpose(N)
    return [[sum(a*b for a, b in zip(r, c)) % p for c in B] for r in M]


def sub(M, N, p):
    return [[(a-b) % p for a, b in zip(r, s, strict=True)]
            for r, s in zip(M, N, strict=True)]


def zero(n, m):
    return [[0]*m for _ in range(n)]


def solve(M, B, p):
    n = len(M[0])
    aug = [list(r)+list(b) for r, b in zip(M, B, strict=True)]
    A, pivots = rref(aug, n, p)
    assert pivots == list(range(n))
    X = [list(r[n:]) for r in A]
    assert mul(M, X, p) == B
    return X


class Model:
    def __init__(self, k, t, z, a, b, p):
        m, n, r = k+z, t+z, max(k, t)
        assert 1 <= k <= n and 0 <= t <= m
        ell = n-k
        q = m*k+t*ell
        s = q+a+b
        N = s+z
        self.shape = k, t, z, a, b, p, m, n, r, q, s, N
        E = [list(u) for u in basis(s)]
        P = zero(m, s)
        U = zero(s, k)
        L = zero(s, ell)
        for i in range(m):
            for j in range(k):
                P[i][i*k+j] = U[i*k+j][j] = 1
        for i in range(t):
            for j in range(ell):
                c = m*k+i*ell+j
                P[i][c] = U[c][0] = L[c][j] = 1
        for i in range(q, s):
            U[i][0] = 1
        if not t:
            # There are no left equations. Extend U inside the core.
            for j in range(ell):
                L[k+j][j] = 1
        first = list(range(k))
        second = [m*k+j if t else k+j for j in range(ell)]
        cols = transpose(U)+transpose(L)+[e for i, e in enumerate(E) if i not in first+second]
        rows = [i*k for i in range(m)]
        Y = P+[e for i, e in enumerate(E) if i not in rows]
        X = transpose(cols)
        Xi = solve(X, E, p)
        Yi = solve(Y, E, p)
        diag = zero(s, s)
        for i in range(r, s):
            diag[i][i] = 1
        core = mul(mul(Yi, diag, p), Xi, p)
        D = Xi[k:m]
        C = [row[t:n] for row in Yi]
        self.base = [x+y for x, y in zip(core, C)]+[row+[0]*z for row in D]
        self.U = U+zero(z, k)
        self.V = [row+[0]*z for row in P[:t]]
        self.Y = Y
        self.X = X
        self.right = [list(basis(N)[j]) for j in first]
        self.left = [list(basis(N)[j]) for j in rows[:t]]
        assert mul(self.base, self.U, p) == zero(N, k)
        if t:
            assert mul(self.V, self.base, p) == zero(t, N)
        assert rank([row[:s] for row in self.base], s, p) == s-k
        assert rank(self.base[:s], N, p) == s-t

    def linearize(self, F):
        k, t, z, a, b, p, m, n, r, q, s, N = self.shape
        ell = n-k
        Y, X = self.Y, self.X
        middle = mul(mul(Y, [row[:s] for row in F[:s]], p), X, p)
        bottom = mul([row[:s] for row in F[s:]], X, p) if z else []
        right = mul(Y, [row[s:] for row in F[:s]], p)
        diag = [0]*s
        for i in range(m):
            for j in range(k):
                diag[i*k+j] = (middle[i][j]-(bottom[i-k][j] if i >= r else 0)) % p
        for i in range(t):
            for j in range(k, n):
                val = (middle[i][j]-(right[i][j-t] if j >= r else 0)) % p
                diag[m*k+i*ell+j-k] = val
                diag[i*k] = (diag[i*k]-val) % p
        for i in range(q+a, s):
            diag[i] = sum(F[i][:s]) % p
        T = [row[:] for row in F]
        for i, x in enumerate(diag):
            T[i][i] = (T[i][i]-x) % p
        V = self.V
        M = self.base
        B = [row[:s] for row in M+self.right]
        rhs = sub(zero(N, k), mul(T, self.U, p), p)
        H = solve(B, rhs+zero(k, k), p)+zero(z, k)
        assert all(sum(row) % p == 0 for row in H[q+a:s])
        J = []
        if t:
            B = [row[:s] for row in transpose(M)+self.left]
            rhs = sub(zero(N, t), transpose(mul(V, T, p)), p)
            J = transpose(solve(B, rhs+zero(t, t), p)+zero(z, t))
        return T, H, J, diag

    def check(self, F, probe=False):
        k, t, z, a, b, p, m, n, r, q, s, N = self.shape
        T, H, J, diag = self.linearize(F)
        if not probe:
            return
        values = []
        eye = [list(row) for row in basis(N)]
        for scale in range(4):
            def step(B, add):
                return [[(x+scale*y) % p for x, y in zip(r, u, strict=True)]
                        for r, u in zip(B, add, strict=True)]
            Y = step(self.U, H)
            V = step(self.V, J)
            M = step(self.base, T)
            A = mul(M, sub(eye, mul(Y, self.right, p), p), p)
            if t:
                A = mul(sub(eye, mul(transpose(self.left), V, p), p), A, p)
                assert mul(V, A, p) == zero(t, N)
            assert mul(A, Y, p) == zero(N, k)
            assert rank(Y, k, p) == k and rank(V, N, p) == t
            v = [sum(row) % p for row in Y]
            assert v[:k] == [1]*k and v[q+a:s] == [1]*b and v[s:] == [0]*z
            assert not any(diag[q:q+a])
            for i in range(s):
                A[i][i] = (A[i][i]+scale*diag[i]) % p
            values.append(A)
        assert values[0] == self.base
        # Exact derivative at zero of the cubic using interpolation.
        weights = (-11, 18, -9, 2)
        assert all((sum(c*M[i][j] for c, M in zip(weights, values))-6*F[i][j]) % p == 0
                   for i, j in product(range(N), repeat=2))


def main():
    rng = Random(6323)
    small, dense, cases = 0, 0, 0
    for k, t, z in product(range(1, 5), range(6), range(5)):
        if abs(k-t) > z:
            continue
        for a, b in [(0, 0), (0, 2), (1, 1), (2, 0)]:
            p = [5, 7, 13, 509, 1619][cases % 5]
            model = Model(k, t, z, a, b, p)
            n = model.shape[-1]
            if n <= 10:
                for i, j in product(range(n), repeat=2):
                    F = zero(n, n)
                    F[i][j] = 1
                    model.check(F)
                    small += 1
            for _ in range(2 if n <= 18 else 1):
                model.check([[rng.randrange(p) for _ in range(n)] for _ in range(n)], True)
                dense += 1
            cases += 1
    print("Prescribed right and left kernels", cases, "coordinate perturbations", small,
          "cubic interpolation checks", dense)


if __name__ == "__main__":
    main()
