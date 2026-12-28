"""Optional second enumeration in the other chart, using NumPy.

Compute the matrix of Frobenius in every five-dimensional algebra.
For a separable fibre the traces of Frobenius and its square count fixed
points of the two permutations. Check the order as well. A singular
Frobenius cannot pass its order check, so switch charts at such a point.
"""
from collections import Counter
from hashlib import sha256

import numpy as np

from normal import regulator, branch

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")

P = 1282033
assert 32*P*P < 2**63


def evaluate(table, x):
    a = np.zeros((len(x), 6), np.int64)
    for c in zip(*[row[::-1] for row in table], strict=True):
        a = (a*x[:, None]+c) % P
    return a


def invert(x):
    y = np.ones_like(x)
    for c in bin(P-2)[2:]:
        y = y*y % P
        if c == "1":
            y = y*x % P
    return y


def spectra(data):
    leading = data[:, 5]
    monic = data[:, :5]*invert(leading)[:, None] % P
    n = len(leading)
    e = np.zeros((n, 5), np.int64)
    e[:, 0] = 1
    x = np.zeros_like(e)
    x[:, 1] = 1

    def product(a, b):
        # Each slot receives at most five products in the convolution,
        # then at most four more during reduction. All inputs are residues.
        c = np.zeros((n, 9), np.int64)
        for j in range(5):
            c[:, j:j+5] += a[:, j:j+1]*b
        for j in (8, 7, 6, 5):
            c[:, j-5:j] -= monic*(c[:, j:j+1] % P)
        return c[:, :5] % P

    fx = e
    for b in bin(P)[2:]:
        fx = product(fx, fx)
        if b == "1":
            fx = product(fx, x)
    w = [e, fx]
    for _ in range(3):
        w.append(product(w[-1], fx))
    f = np.stack(w, axis=1)
    f2 = f @ f % P
    f3 = f2 @ f % P
    f6 = f3 @ f3 % P
    key = f.trace(axis1=1, axis2=2) % P * 10 + f2.trace(axis1=1, axis2=2) % P
    code = np.full(n, 98, dtype=np.uint8)
    identity = np.eye(5, dtype=np.int64)
    orders = [f, f2, f3, f2, f2 @ f2 % P, f6, f2 @ f3 % P]
    for j, (k, power) in enumerate(zip([55, 35, 22, 15, 11, 2, 0], orders, strict=True)):
        code[(key == k) & (power == identity).all(axis=(1, 2)) & (leading != 0)] = j
    return code


def verify():
    u, v = branch(regulator(29))
    out = bytearray()
    switch = []
    for i in range(0, P, 16384):
        x = np.arange(i, min(P, i+16384), dtype=np.int64)
        h = spectra(evaluate(v, x))
        bad = h == 98
        if bad.any():
            switch.extend(list(map(int, x[bad])))
            h[bad] = spectra(evaluate(u, x[bad]))
        out.extend(h.tobytes())
    out.extend(spectra(np.array([[x[-1] for x in v]], dtype=np.int64)).tobytes())
    assert switch == [168688, 218143, 420980, 556898, 944094, 1193223]
    assert [i for i, x in enumerate(out) if x == 98] == [168688, 1193223]
    out[168688], out[1193223] = 7, 8
    assert len(out) == P+1
    digest = sha256(out).hexdigest()
    assert digest == "1d36bf4f3d82c61b1f71c014e458424193ce36a1e5c45e615da346e8ee8c9d2a"
    print("Frobenius traces", sorted(Counter(out).items()), digest)


if __name__ == "__main__":
    verify()
