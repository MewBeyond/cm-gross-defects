"""Degree schedules and the algebraic identities for splitting a block."""
from collections import deque
from itertools import product
from math import comb, factorial
from pathlib import Path


if not __debug__:
    raise RuntimeError("Run Python with assertions enabled")


def thresholds():
    assert factorial(8) > 2*comb(42, 3) == 22960
    assert 8**5 > 22960
    for u in range(33, 43):
        assert comb(u-1, 4) > 22960
        assert all(comb(u-1, r) > 22960 for r in range(4, (u-1)//2+1))
        assert 2*8 < u and u-9 >= 3*8
        assert all(u-j >= 33 for j in range(7) if u >= 39)
    tests = 0
    # All values in the parameter inequalities of the small-index argument.
    for n in range(39, 43):
        assert factorial(n-1) < factorial(n)//2
        for m in (1, 2, 3):
            cap = comb(n, m)
            for r in range(1, n//2+1):
                c = comb(n, r)
                if r >= m:
                    assert c >= cap
                for d in range(c, cap):
                    assert 0 < r < m
                    q = d//c
                    if q >= n-r:
                        assert (r, m) == (1, 3)
                        assert d >= n*(n-1)
                        assert q < comb(n-1, 2)
                        assert q//(n-1) < n-2
                    tests += 1
    return tests


def lists(n, m):
    """Choose cuts in a string of m target labels and read off the costs."""
    out = []
    for mask in range(1 << (m-1)):
        cuts = [0]+[i for i in range(1, m) if mask & (1 << (i-1))]+[m]
        out.append(tuple(comb(n-a, b-a) for a, b in zip(cuts, cuts[1:])))
    return sorted(out)


def schedules(n, m):
    # On one side charge the largest affordable block at every step.
    # On the other side track every subsequence of a minimal list.
    # The product automaton includes arbitrary finite prefixes. Thresholds
    # and their predecessors cover every nonnegative integer degree bound.
    rows = lists(n, m)
    bounds = sorted({0, 1} | {d-j for row in rows for d in row for j in (0, 1)})
    q = deque([(0, (0,)*len(rows))])
    done = set()
    while q:
        a, pos = key = q.popleft()
        if key in done:
            continue
        done.add(key)
        assert (a == m) == any(i == len(row) for i, row in zip(pos, rows))
        for d in bounds:
            b = max([0]+[i for i in range(1, m-a+1) if comb(n-a, i) <= d])
            new = tuple(i+int(i < len(row) and d >= row[i]) for i, row in zip(pos, rows))
            q.append((a+b, new))
    return len(done), len(bounds)*len(done)


def plus(x, y):
    return x[0]+y[0], x[1]+y[1]


def times(x, y):
    # a + b*w with w*w = -1 - w.
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c-b*d


def cube(x):
    return times(times(x, x), x)


def splitting():
    # Polynomial identities of degree at most six in each variable.
    # Testing a seven-element grid over the integers is interpolation.
    w = 0, 1
    v = times(w, w)
    assert cube(w) == (1, 0) and w != (1, 0)
    assert (479599-1) % 3 == 0
    count = 0
    for x, y, z in product(range(-3, 4), repeat=3):
        e1, e2, e3 = x+y+z, x*y+x*z+y*z, x*y*z
        a, b = (x-z, y-z), (x-y, z-y)
        u, t = cube(a), cube(b)
        assert plus(u, t) == (2*e1**3-9*e1*e2+27*e3, 0)
        assert times(u, t) == ((e1**2-3*e2)**3, 0)
        for i, j, k in ((a, b, x), (times(a, v), times(b, w), y),
                        (times(a, w), times(b, v), z)):
            assert plus((e1, 0), plus(i, j)) == (3*k, 0)
        count += 1
    return count


def audit():
    assert lists(42, 3) == [(42, 41, 40), (42, 820), (861, 40), (11480,)]
    assert lists(42, 2) == [(42, 41), (861,)]
    assert lists(41, 2) == [(41, 40), (820,)]
    src = (Path(__file__).resolve().parents[1]/"paper"/"supply.tex").read_text("utf8")
    for m in (2, 3):
        for row in lists(42, m):
            assert "("+",".join(map(str, row))+")" in src
    states, edges = map(sum, zip(*(schedules(n, m) for n in range(40, 43)
                                    for m in range(1, n-38))))
    print("Small-index cases", thresholds(), "cubic interpolation points", splitting())
    print("All ordered degree bounds", states, "states", edges, "transitions")


if __name__ == "__main__":
    audit()
