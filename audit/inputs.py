"""Recover a rectangular pair from actual entries. Test all sublists of
small prescribed words with and without a cap on the number of outputs.
"""
from itertools import combinations, product
from random import Random

from flags import transpose
from geometry import basis, dot, rank, rref
from spectrum import chart, parts

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def linear(M, b, p, q):
    """Solve a square system over the residue ring using unit pivots."""
    n = len(M)
    T = [row+[y] for row, y in zip(M, b, strict=True)]
    for j in range(n):
        i = next(i for i in range(j, n) if T[i][j] % p)
        T[i], T[j] = T[j], T[i]
        scale = pow(T[j][j], -1, q)
        T[j] = [v*scale % q for v in T[j]]
        for i in range(n):
            if i != j:
                T[i] = [(a-T[i][j]*b) % q for a, b in zip(T[i], T[j], strict=True)]
    x = [row[-1] for row in T]
    assert [dot(row, x, q) for row in M] == b
    return x


def plan(s, k, z, t, Y, p):
    R, d, x = parts(s, z, Y)
    n, u, v = s+z, s-k, s-t
    for i in range(s):
        R[i][i] = (R[i][i]-d[i]) % p
    if not all(a % p for a in x[:s]):
        return None
    # The extra z columns and z rows can be essential to the two minors.
    eligible = [*range(u), *range(s, n)]
    _, cols = rref([[R[i][j] for j in eligible] for i in range(v)], u+z, p)
    _, rows = rref(transpose([r[:u] for r in R]), n, p)
    if len(cols) != v or len(rows) != u:
        return None
    cols = [eligible[j] for j in cols]
    cells = [*product(range(v), eligible), *product(range(s, n), range(u)),
             *product(range(v, s), cols), *product(rows, range(u+1, s))]
    Q = k*(k+z)+t*(t+z-k)
    assert len(set(cells)) == len(cells) == s*s+2*s*z-(s+Q-k)
    return cells, rows, cols


def recover(s, k, z, t, stored, rows, cols, d, x, p, q):
    # The function receives no other entries, pivot coefficients or chart parameters.
    n, u, v = s+z, s-k, s-t
    A = [[None]*n for _ in range(n)]
    for (i, j), a in stored.items():
        A[i][j] = (a-(d[i] if i == j else 0)) % q
    eligible = [*range(u), *range(s, n)]
    for i in range(v, s):
        a = linear([[A[l][j] for l in range(v)] for j in cols], [A[i][j] for j in cols], p, q)
        for j in eligible:
            A[i][j] = dot(a, [A[l][j] for l in range(v)], q)
    for j in range(u+1, s):
        b = linear([A[i][:u] for i in rows], [A[i][j] for i in rows], p, q)
        for i in range(n):
            A[i][j] = dot(b, A[i][:u], q)
    for i in range(n):
        A[i][u] = -sum(A[i][j]*x[j] for j in range(s) if j != u)*pow(x[u], -1, q) % q
        assert dot(A[i][:s], x[:s], q) == 0
    for i in range(s):
        A[i][i] = (A[i][i]+d[i]) % q
    return [r if i < s else r[:s]+[0]*z for i, r in enumerate(A)]


def actual():
    rng = Random(382521)
    count = lifts = extra = 0
    for s in range(1, 10):
        for k in range(1, s+1):
            for z in range(4):
                for t in range(max(k-z, 0), min(s, k+z)+1):
                    Q = k*(k+z)+t*(t+z-k)
                    m = s*s+2*s*z+s-Q+k-1
                    for p in (7, 101, 1619):
                        for trial in range(200):
                            a = [rng.randrange(p) for _ in range(m)]
                            data = plan(s, k, z, t, chart(s, k, z, t, a, p), p)
                            if data:
                                break
                        assert data is not None
                        cells, rows, cols = data
                        extra += int(any(i >= s for i in rows+cols))
                        for r in (1, 2, 5):
                            q = p**r
                            b = [x+p*rng.randrange(q//p) for x in a]
                            Y = chart(s, k, z, t, b, q)
                            R, d, x = parts(s, z, Y)
                            stored = {(i, j): R[i][j] for i, j in cells}
                            assert recover(s, k, z, t, stored, rows, cols, d, x, p, q) == R
                            lifts += 1
                        count += 1
    print("Actual-entry lists, using extra rows or columns, ring reconstructions", count, extra, lifts)


def subsets(X):
    return (s for n in range(len(X)+1) for s in combinations(X, n))


def words():
    # After removing common independent directions, a marked coordinate
    # is either a matrix entry or that entry plus an independent output.
    models = sublists = tests = 0
    for f in range(6):
        for word in product(range(3), repeat=f):
            m = f-word.count(2)
            for extra in range(2):
                for g in range(2):
                    n = f+word.count(1)+g+extra
                    e = basis(n)
                    V = e[f:f+word.count(1)+g]
                    u = list(e[f:f+g])+list(e[len(V)+f:])
                    j = g
                    for i, tag in enumerate(word):
                        if tag == 0:
                            u.append(e[i])
                        elif tag == 1:
                            u.append(tuple(a+b for a, b in zip(e[i], e[f+j], strict=True)))
                            j += 1
                    assert rank(u+e[:f], n, 101) == n
                    models += 1
                    for I in subsets(range(f)):
                        a = m+extra+sum(word[i] == 2 for i in I)
                        b = a+g+sum(word[i] == 1 for i in I)
                        R = u+[e[i] for i in I]
                        assert rank(R, n, 101) == b
                        opt = [n+1]*(len(V)+1)
                        for v in subsets(V):
                            cost = rank(R+list(v), n, 101)-len(v)
                            opt[len(v)] = min(opt[len(v)], cost)
                            tests += 1
                        assert opt == [max(a, b-j) for j in range(len(V)+1)]
                        sublists += 1
    print("Entry words, sublists, output subsets", models, sublists, tests)


if __name__ == "__main__":
    actual()
    words()
