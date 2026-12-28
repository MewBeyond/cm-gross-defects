"""Exact factor statistics on the full prime-field line.

The quintics are obtained by projection of a moving degree-five section.
A Frobenius power computes the number of rational roots. The sign of
Frobenius distinguishes the two possible types for zero or one root.
"""
from collections import Counter
from hashlib import sha256

import cover as C
import descent as D

if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


TYPES = ((1, 1, 1, 1, 1), (1, 1, 1, 2), (1, 1, 3), (1, 2, 2), (1, 4), (2, 3), (5,))


def frobenius(h, p):
    """Compute X^p modulo a monic quintic by squaring and shifting."""
    A, B, C0, D0, E = h[:5]
    a, b, c, d, e = 0, 1, 0, 0, 0
    for bit in bin(p)[3:]:
        x = e*e % p
        y = (2*d*e-x*E) % p
        z = (2*c*e+d*d-x*D0-y*E) % p
        w = (2*(b*e+c*d)-x*C0-y*D0-z*E) % p
        a, b, c, d, e = ((a*a-w*A) % p,
                         (2*a*b-w*B-z*A) % p,
                         (2*a*c+b*b-w*C0-z*B-y*A) % p,
                         (2*(a*d+b*c)-w*D0-z*C0-y*B-x*A) % p,
                         (2*(a*e+b*d)+c*c-w*E-z*D0-y*C0-x*B) % p)
        if bit == "1":
            a, b, c, d, e = -e*A % p, (a-e*B) % p, (b-e*C0) % p, (c-e*D0) % p, (d-e*E) % p
    return [a, b, c, d, e]


def resultant(A, B, p):
    r = 1
    while len(B) > 1:
        a, b = len(A)-1, len(B)-1
        _, R = C.divmodp(A, B)
        if not R:
            return 0
        r = r*(-1)**(a*b)*B[-1]**(a-len(R)+1) % p
        A, B = B, R
    return r*B[0]**(len(A)-1) % p if B else 0


def status(v, p, check=False):
    if not v[-1]:
        return None
    inv = pow(v[-1], -1, p)
    h = [c*inv % p for c in v]
    delta = resultant(h, C.deriv(h), p)
    if not delta:
        return None
    t = frobenius(h, p)
    if check:
        assert t == D.poly_pow([0, 1], p, h)
    t[1] -= 1
    a = D.gcd_degree(h, t)
    if a in (0, 1):
        sign = pow(delta, (p-1)//2, p)
        n = (6 if a == 0 else 3) + ((-1 if a == 0 else 1) if sign == p-1 else 0)
    else:
        n = {2: 2, 3: 1, 5: 0}[a]
    if check:
        assert TYPES[n] == D.splitting(h)
    return n


def full_line(projections, p):
    assert D.p == C.p == p == 1282033
    cycles = Counter()
    exceptions = {}
    states = bytearray()
    for i in range(p+1):
        t = i if i < p else None
        if t == 168688:
            states.append(7)
            continue
        if t == 1193223:
            states.append(8)
            continue
        check = (i % 3001 == 0 or i < 20 or i == p)
        a = status([C.at(h, t) for h in projections[0]], p, check)
        if check or a is None:
            b = status([C.at(h, t) for h in projections[1]], p, True)
            if a is None:
                assert b is not None
                exceptions[i] = b
                a = b
            else:
                assert a == b or b is None
        states.append(a)
        cycles[TYPES[a]] += 1
    assert [cycles[c] for c in TYPES] == [10866, 106700, 213201, 160280, 320567, 213571, 256847]
    assert exceptions == {276720: 2, 852412: 3, 1157820: 5}
    assert sum(v for t, v in cycles.items() if 1 in t)+1 == 811615
    assert sum(v*t.count(1) for t, v in cycles.items())+3 == 1281682
    assert sha256(states).hexdigest() == "1d36bf4f3d82c61b1f71c014e458424193ce36a1e5c45e615da346e8ee8c9d2a"
    print("ordinary fibres", [cycles[c] for c in TYPES], "switched", exceptions)
    print("parameter digest", sha256(states).hexdigest())
    print("simple rational sheet", sum(v for t, v in cycles.items() if 1 in t)+1)
    print("rational points", sum(v*t.count(1) for t, v in cycles.items())+3)
    return cycles, states
