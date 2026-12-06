#!/usr/bin/env python3
"""Independent re-enumeration of the local tables of ANS-027A (Lemma 2, Theorem 4's obstruction, Theorem 5).

Model (written from the successor formula a(t+1) = sum_{d | a(t)} C_t(d) - 1, with C(1) = 3, C(2) = 2 frozen):
outputs of a late source must lie in S = 3N u 4N (every fixed value outside S occurs finitely often under W_2,
and all outputs here are < 100, so one cutoff serves all of them).

Lemma 2: the j-th visit (inclusive count j) of 2p outputs 4 + j + C(p); of p^2: 2 + j + C(p); of pq: 2 + j + s,
s = C(p) + C(q). Large primes occur exactly twice (counts in {0,1,2}); the count sequence along the target's visits is
nondecreasing; the compulsory arrival A (from 3) comes after A of every prime factor (count >= 1 each), the
compulsory arrival B (from 4) after B of every prime factor (all counts 2); A and B are different visits.
Theorem 5: target visit j outputs b + j + D, D in [0, 2k] nondecreasing; exactly one A-visit, at D = k; exactly one
B-visit, at D = 2k, after the A-visit; all other visits E.
"""
from itertools import product

def inS(m):
    return m % 3 == 0 or m % 4 == 0

def lemma2_family(off, levels, a_ok, b_ok, maxlen=14):
    """off: output = off + j + c_j; levels: possible count values; a_ok(c), b_ok(c): admissible A/B states.
    Returns the set of count arrays (c_1..c_m) admitting some choice of A- and B-visits."""
    res = set()
    def rec(arr):
        m = len(arr)
        if m >= 2:
            # need distinct visits iA != iB with a_ok, b_ok (no order imposed here, as in Lemma 2)
            if any(a_ok(arr[i]) and b_ok(arr[k]) for i in range(m) for k in range(m) if i != k):
                res.add(tuple(arr))
        if m == maxlen:
            return
        for c in levels:
            if arr and c < arr[-1]:
                continue
            if inS(off + m + 1 + c):
                rec(arr + [c])
    rec([])
    return res

def show(name, off, arrs):
    for a in sorted(arrs, key=lambda x: (len(x), x)):
        print("  %-4s mu=%d counts=%s outputs=%s" % (name, len(a), a, [off + j + 1 + c for j, c in enumerate(a)]))

print("Lemma 2 (re-enumerated):")
t2p = lemma2_family(4, [0, 1, 2], lambda c: c >= 1, lambda c: c == 2); show("2p", 4, t2p)
tp2 = lemma2_family(2, [0, 1, 2], lambda c: c >= 1, lambda c: c == 2); show("p^2", 2, tp2)
tpq = lemma2_family(2, [0, 1, 2, 3, 4], lambda s: s >= 2, lambda s: s == 4); show("pq", 2, tpq)
claimed = {
    "2p": {(1, 2), (1, 2, 2)},
    "p^2": {(1, 2), (0, 0, 1, 2), (0, 0, 1, 2, 2)},
    "pq": {(3, 4), (0, 2, 4), (0, 4, 4), (1, 2, 4), (1, 4, 4), (3, 4, 4), (0, 0, 1, 2, 2, 4)},
}
ok2 = t2p == claimed["2p"] and tp2 == claimed["p^2"] and tpq == claimed["pq"]
print("Lemma 2 table agrees with ANS-027A:", ok2)
# The remark after Lemma 2: with p fixed and q large, all visits of pq are after both visits of p, so s >= 2.
rem = {a for a in tpq if min(a) >= 2}
print("Remark: arrays with all s >= 2:", sorted(rem), "(claimed (3,4), (3,4,4))", rem == {(3, 4), (3, 4, 4)})

# Theorem 4: the 2pq obstruction if mu(2p) = 3: output 9 + j + D, D <= 3 before B(q), and A(2pq) before B(q) at D = 3.
print("Theorem 4: visits of 2pq before B(q) (D <= 3) with outputs in S:")
pre = []
def rec4(arr):
    if arr:
        pre.append(tuple(arr))
    for D in range(0, 4):
        if arr and D < arr[-1]:
            continue
        if inS(9 + len(arr) + 1 + D):
            rec4(arr + [D])
rec4([])
print("  admissible D-arrays before B(q):", pre, "; any with a visit at D = 3:", any(3 in a for a in pre))

def thm5(b, k, maxlen=12):
    hist = set()
    def rec(seq, aseen, bseen):
        # seq: list of (D, label)
        if bseen:
            hist.add(tuple((b + i + 1 + D, lab) for i, (D, lab) in enumerate(seq)))
        if len(seq) == maxlen:
            return
        lastD = seq[-1][0] if seq else 0
        for D in range(lastD, 2 * k + 1):
            out = b + len(seq) + 1 + D
            if not inS(out):
                continue
            rec(seq + [(D, "E")], aseen, bseen)
            if not aseen and D == k:
                rec(seq + [(D, "A")], True, bseen)
            if aseen and not bseen and D == 2 * k:
                rec(seq + [(D, "B")], aseen, True)
    rec([], False, False)
    return hist

def fmt(h):
    return ",".join("%d%s" % (o, l) for o, l in h)

claimed5 = {
    (8, 3): {"12A,16B", "12A,15E,16E,18B"},
    (12, 3): {"16A,20B", "16A,20B,21E", "16A,20E,21B", "16A,18E,21B", "15E,16E,18A,20E,21E,24B"},
    (6, 2): {"9A,12B"},
    (8, 2): {"9E,12A,15B", "9E,12A,15B,16E", "9E,12A,15E,16B"},
    (9, 2): {"12A,15B", "12A,15B,16E", "12A,15E,16B"},
}
ok5 = True
for (b, k), cl in claimed5.items():
    got = {fmt(h) for h in thm5(b, k)}
    print("Theorem 5 b=%d k=%d: %s ; agrees: %s" % (b, k, sorted(got), got == cl))
    if got != cl:
        ok5 = False
        print("   only in mine:", sorted(got - cl), " only in report:", sorted(cl - got))
print("ALL OK" if ok2 and ok5 and rem == {(3, 4), (3, 4, 4)} and not any(3 in a for a in pre) else "DIFFERENCES")
