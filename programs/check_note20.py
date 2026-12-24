#!/usr/bin/env python3
"""Checks for note 20: the two layouts, the pattern of section 9.1, the minimal prefixes of section 9.3, and the counts. Standard library only.
Usage: python3 programs/check_note20.py [N]   (N = number of terms for the counts, default 10**6)"""
import sys
from fractions import Fraction as F
from itertools import product


def layout(name, alpha, b, x, pairs):
    a, b, x = F(alpha), [F(t) for t in b], [F(t) for t in x]
    m, R = len(b), len(pairs)
    s = [b[i - 1] + b[j - 1] for i, j in pairs]
    assert b == sorted(set(b)) and x == sorted(set(x)) and len(x) == R + 1
    assert b[-1] < a * x[0]                                            # (L1)
    assert all(x[k] < s[k] < a * x[k + 1] for k in range(R))           # (L2)
    assert R > 2 * m                                                   # (L3)
    delta = min([a * x[0] - b[-1]] + [min(s[k] - x[k], a * x[k + 1] - s[k]) for k in range(R)])
    n = 0
    for c in product(*[sorted(set(p)) for p in pairs]):                # every way to charge
        assert max(c.count(i) for i in range(1, m + 1)) >= 3
        n += 1
    print(f"{name}: alpha*x1 - b_m = {float(a * x[0] - b[-1])}, delta = {float(delta)}, {n} ways to charge, all have a size charged 3 times")
    for k in range(R):
        print("  ", k + 1, float(x[k]), float(x[k + 1]), pairs[k], float(s[k]), float(s[k] - x[k]), float(a * x[k + 1] - s[k]))


def primes(lo, hi):
    f = bytearray([1]) * (hi + 1)
    f[0] = f[1] = 0
    for i in range(2, int(hi ** 0.5) + 1):
        if f[i]:
            f[i * i::i] = bytearray(len(f[i * i::i]))
    return [p for p in range(lo, hi + 1) if f[p]]


def pattern():
    """One visit of 6 at U = 2q-2 for each q, extra ones between; a visit outputs U + c + 5, c = earlier 6's."""
    ps = primes(10007, 20011)
    c = extra = 0
    last = 2 * ps[0] - 6
    for q in ps:
        U = 2 * q - 2
        while (U + c + 5) % 3:
            last = next(u for u in range(last, U + 1) if (u + c + 5) % 3 == 0)
            c += 1
            extra += 1
        assert last <= U and (U + c + 5) % 3 == 0
        c += 1
        last = U
    print(f"pattern: {len(ps)} primes, {extra} extra visits of 6, every output is a multiple of 3")


def histories(e):
    """Section 9.3: the minimal prefixes c_1 <= c_2 <= ... <= 5 that admit five deliveries; the j-th output is 7 + c_j + j."""
    E, res = (3, 4, 5, 7, e), []

    def rec(c, done):
        if done == 5:
            res.append(tuple(c))
            return
        for x in range(c[-1] if c else 0, 6):
            y = 7 + x + len(c) + 1
            if y not in (8, 11, 13) and any(y % d == 0 for d in E):
                rec(c + [x], done + (x >= done + 1))
    rec([], 0)                     # no length limit: at most 5 numbers can be skipped, so the recursion ends
    return res


def all_histories(e):
    """Number of sequences that end at a chosen fifth delivery; a visit that could be a delivery may be an extra one."""
    E, res = (3, 4, 5, 7, e), 0

    def rec(c, done):              # done = greatest number of deliveries that the visits so far admit
        nonlocal res
        for x in range(c[-1] if c else 0, 6):
            y = 7 + x + len(c) + 1
            if y not in (8, 11, 13) and any(y % d == 0 for d in E):
                res += (x == 5 and done >= 4)      # this visit is chosen as the fifth delivery
                rec(c + [x], done + (x >= done + 1))
    rec([], 0)
    return res


def check_histories():
    out = lambda c: [7 + x + j + 1 for j, x in enumerate(c)]
    H = histories(10 ** 6 + 3)
    for c in H:
        print("  ", c, out(c))
    top = max(max(out(c)) for c in H)
    stuck = (1, 1, 2, 4, 4, 5)
    assert [c for c in H if all(y % 7 for y in out(c))] == [stuck]
    assert all(histories(e) == H for e in range(22, 200))
    assert all(stuck in histories(e) for e in (17, 19))
    assert all_histories(22) == 8 and all(all_histories(e) == 7 for e in range(23, 200))
    print(f"minimal prefixes: {len(H)} for 22 <= e < 200, largest output {top}; only {stuck} has no multiple of 7")
    print("histories that end at a chosen fifth delivery: 8 for e = 22, 7 for 23 <= e < 200")


def counts(N):
    spf = list(range(N + 2))
    for i in range(2, int((N + 1) ** 0.5) + 1):
        if spf[i] == i:
            for j in range(i * i, N + 2, i):
                if spf[j] == j:
                    spf[j] = i
    C = [0] * (N + 2)
    C[1] = 1                       # C counts the positions <= t-1
    x = 2                          # x = a(t)
    marks = {10 ** e for e in range(3, 10)} | {N}
    for t in range(2, N + 1):
        ds, y = [1], x
        while y > 1:
            p, e = spf[y], 0
            while y % p == 0:
                y //= p
                e += 1
            ds = [d * p ** k for d in ds for k in range(e + 1)]
        nxt = sum(C[d] for d in ds)
        C[x] += 1                  # now C counts the positions <= t
        if t in marks:
            print("counts of 3,4,5,6,7,8,11,13 up to", t, [C[v] for v in (3, 4, 5, 6, 7, 8, 11, 13)])
        x = nxt


layout("Table 1", "1", ["1", "1.1", "1.21", "1.331"],
       ["1.5", "2.05", "2.15", "2.205", "2.25", "2.32", "2.4", "2.425", "2.5", "2.6", "2.7"],
       [(1, 1), (1, 2), (2, 2), (1, 3), (2, 3), (1, 4), (3, 3), (2, 4), (3, 4), (4, 4)])
layout("Table 2", "0.9399", ["1", "1.18", "1.63", "1.87"],
       ["1.995", "2.154", "2.34", "2.57", "2.804", "3.02", "3.253", "3.484", "3.732", "3.989"],
       [(1, 1), (1, 2), (2, 2), (1, 3), (2, 3), (2, 4), (3, 3), (3, 4), (4, 4)])
# Remark in section 4: without the pair (1, 1) there is a layout for alpha = 0.99 with b_4 > 2*alpha*b_1.
rb, rp = ["1", "1.5", "1.8", "2.2"], [(1, 2), (1, 3), (2, 2), (1, 4), (2, 3), (3, 3), (2, 4), (3, 4), (4, 4)]
rs = [F(rb[i - 1]) + F(rb[j - 1]) for i, j in rp]
ra = F("0.99")
rx = [(F(rb[3]) / ra + rs[0]) / 2] + [(rs[k] / ra + rs[k + 1]) / 2 for k in range(8)] + [rs[8] / ra + 1]
layout("Remark", ra, rb, rx, rp)
assert F(rb[3]) > 2 * ra * F(rb[0])
pattern()
check_histories()
counts(int(sys.argv[1]) if len(sys.argv) > 1 else 10 ** 6)
