"""A real obstruction using integer quadratic forms only.

The final form is strictly diagonally dominant. Its value on every
proposed vector of three-row minors is a sum of nonpositive terms.
No root counting, numerical linear algebra or complex data are needed.
"""
from fractions import Fraction as Q
from itertools import combinations
import json
from pathlib import Path
import re

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

HERE = Path(__file__).resolve().parent
TRIPLES = list(combinations(range(9), 3))


def minor(i, j, k):
    if len({i, j, k}) < 3:
        return 0, 0
    h = TRIPLES.index(tuple(sorted((i, j, k))))
    return h, 1 if (i-j)*(j-k)*(k-i) > 0 else -1


def read():
    src = (HERE.parent/"paper"/"nine.tex").read_text(encoding="utf8")
    txt = src.split(r"\begin{pmatrix}")[1].split(r"\end{pmatrix}")[0]
    mat = [[int(t) for t in re.findall(r"-?\d+", s)] for s in txt.strip().splitlines()]
    assert len(mat) == 9 and all(len(row) == 9 for row in mat)
    assert all(t in (-1, 0, 1) for row in mat for t in row)
    data = json.loads((HERE/"positive.json").read_text(encoding="utf8"))
    def integral(x):
        return all(map(integral, x)) if type(x) is list else type(x) is int
    assert integral(data)
    return mat, data


def matrix(mat, data):
    polys, squares, labels, linear = data
    assert list(map(len, data)) == [189, 42, 63, 63]
    C = [[0]*84 for _ in range(84)]
    for pos, row in zip(labels, linear, strict=True):
        assert 0 <= pos < 81 and len(row) == 84
        i, j = divmod(pos, 9)
        assert i != j
        for k in range(9):
            u, a = minor(i, j, k)
            for v, c in enumerate(row):
                C[u][v] += a*mat[i][k]*c
    for i, j, S, weight in polys:
        assert 0 <= i < j < 9 and len(S) == len(set(S)) == 4
        assert sorted(S) == S and 0 <= S[0] and S[-1] < 9
        for n, k in enumerate(S):
            u, a = minor(i, j, k)
            v, b = minor(*(S[:n]+S[n+1:]))
            C[u][v] += weight*(-1)**n*a*b
    for keys, signs, weight in squares:
        assert weight > 0 and all(0 <= i < 84 for i in keys)
        assert len(set(keys)) == len(keys) and all(abs(t) == 1 for t in signs)
        pairs = list(zip(keys, signs, strict=True))
        for u, a in pairs:
            for v, b in pairs:
                C[u][v] -= weight*a*b
    return C


def check_lean(mat, data, C, changes):
    """Decode the literal tables and compare them to integer computations."""
    from ast import literal_eval

    root = HERE.parent/"lean"/"Gross"
    cert = (root/"NineData.lean").read_text(encoding="utf8")
    coeff = (root/"CheckedRows.lean").read_text(encoding="utf8")
    pivots = (root/"PivotData.lean").read_text(encoding="utf8")

    def decode(m):
        raw = m.group(1)
        assert len(raw) == 420
        return str([int(raw[i:i+5])-50000 for i in range(415, -1, -5)])

    def array(src, name):
        part = src.split("def "+name+" : ")[1].split(":=", 1)[1].split("\ndef ")[0].split("\n\n")[0]
        if "fun i =>" in part:
            part = part.split("fun i =>")[1].split(".getD")[0]
        return literal_eval(re.sub(r"readRow 84 (\d+)", decode, part.strip()))

    assert array(cert, "ternary") == mat
    polys, squares, labels, linear = data
    assert array(cert, "polynomials") == [(i, j, *s, h) for i, j, s, h in polys]
    assert array(cert, "squares") == [(list(zip(u, v)), w) for u, v, w in squares]
    assert array(cert, "multipliers") == [(*divmod(ix, 9), t)
                                         for ix, t in zip(labels, linear, strict=True)]
    assert array(coeff, "coeffRows") == C and array(coeff, "errRows") == changes
    assert array(pivots, "pivotV") == [1, 0, 1, -2, 0, 0, 1, 1, -1]
    assert array(pivots, "pivotW") == [0, 2, -2, 4, 1, 2, -5, 2, -4]
    shift = array(pivots, "firstShift")
    assert shift == [2, 0, -1, 2, 0, 0, 0, 0, 0]
    stage = array(pivots, "stage")
    assert stage == [[t-shift[i]*(i == j) for j, t in enumerate(row)]
                     for i, row in enumerate(mat)]

    # Check multiplication on the other side and all zero padding.
    for name, A, skip, control, den, bound in [
        ("rightV", mat, (0, 2, 3), (0, 4, 5), 3, 8),
        ("rightW", stage, (4, 5), (0, 4), 4, 9)
    ]:
        B = array(pivots, name)
        assert max(sum(map(abs, row)) for row in B) == den*bound
        for i in range(9):
            for j in range(9):
                if i in control or j in skip:
                    assert B[i][j] == 0
                if i not in control and j not in control:
                    assert sum(B[i][k]*A[k][j] for k in range(9)) == den*(i == j)
    print("Order nine, Lean literals and both padded inverses agree")


def verify():
    mat, data = read()
    C = matrix(mat, data)
    G = [[a+b for a, b in zip(row, col)] for row, col in zip(C, zip(*C))]
    margins = [2*row[i]-sum(map(abs, row)) for i, row in enumerate(G)]
    assert min(margins) == 122 and max(margins) == 167
    changes = [[0]*84 for _ in range(84)]
    for pos, row in zip(data[2], data[3], strict=True):
        i, j = divmod(pos, 9)
        for k in range(9):
            u, s = minor(i, j, k)
            if s:
                for v, t in enumerate(row):
                    changes[u][v] += abs(t)
    loss = [sum(map(sum, zip(r, c))) for r, c in zip(changes, zip(*changes))]
    check_lean(mat, data, C, changes)
    slack = min(20000*m-s for m, s in zip(margins, loss))
    assert slack == 559852
    paper = (HERE.parent/"paper"/"nine.tex").read_text(encoding="utf8")
    assert all(str(t) in paper for t in [122, 167, 559852, 20000])
    print("Order nine, radius 1/20000, minimum scaled margin", slack)
    # Perturbation of the two pivot systems in the rank-seven witness.
    eps = Q(1, 20000)
    dv = 8*7*eps/(1-48*eps)
    dl = (10*dv+eps*(7+6*dv))/(1-dv)
    dn = dl+8*eps
    dw = 9*5*dn/(1-9*dn)
    assert 0 < dv < Q(3, 1000) and dn < Q(3, 100) and 0 < dw < 2
    print("Order nine, positive integer form, diagonal margins", min(margins), max(margins))
    print("Increasing triples", len(C), "linear multipliers 63, Pluecker terms 189, squares 42")


if __name__ == "__main__":
    verify()
