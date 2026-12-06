#!/usr/bin/env python3
"""Re-enumeration of the 19 target profiles of ANS-035A (fresh rank-three targets), from the model:
visit j outputs v_j = 2 + j + D_j (odd target), D nondecreasing in [0, m]; v_1 = 3 (fresh first visit, D = 0, E);
all outputs in S = 3N u 4N; exactly one A-visit at D = h (visit >= 2) and one B-visit at D = g after it; other visits E.
Counts labelled words and words avoiding 4N minus 3N; also checks Proposition 2 (squarefree: no word avoids it) and
the coordinator's remark (squarefree, e = 0: the A-visit is not visit 2 or 3)."""
def inS(v): return v % 3 == 0 or v % 4 == 0
def inV(v): return v % 4 == 0 and v % 3 != 0
def words(m, h, g):
    out = []
    def rec(seq, D, a_seen, b_seen):
        if b_seen:
            out.append(tuple(seq))
        j = len(seq) + 1
        if j > 2 * (m + 1): return
        for Dn in range(D, m + 1):
            v = 2 + j + Dn
            if not inS(v): continue
            if not a_seen and Dn > h: break
            if a_seen and not b_seen and Dn > g: break
            rec(seq + [(v, 'E')], Dn, a_seen, b_seen)
            if not a_seen and Dn == h: rec(seq + [(v, 'A')], Dn, True, False)
            if a_seen and not b_seen and Dn == g: rec(seq + [(v, 'B')], Dn, True, True)
    rec([(3, 'E')], 0, False, False)
    return out
profiles = [("pqr e=%d" % e, 12 + 4 * e, 9 + 4 * e, 12 + 4 * e) for e in range(4)]
profiles += [("p2q s=2 t=2", 8, 6, 8), ("p2q s=2 t=6", 12, 10, 12), ("p2q s=4 t=2", 10, 8, 10), ("p2q s=4 t=6", 14, 12, 14),
             ("p2q s=5 t=2", 11, 8, 10), ("p2q s=5 t=2", 11, 8, 11), ("p2q s=5 t=2", 11, 9, 11),
             ("p2q s=5 t=6", 15, 12, 14), ("p2q s=5 t=6", 15, 12, 15), ("p2q s=5 t=6", 15, 13, 15)]
profiles += [("p3 s=2", 4, 3, 4), ("p3 s=4", 6, 5, 6), ("p3 s=5", 7, 5, 6), ("p3 s=5", 7, 5, 7), ("p3 s=5", 7, 6, 7)]
total = 0
for name, m, h, g in profiles:
    W = words(m, h, g)
    av = [w for w in W if not any(inV(v) for v, _ in w)]
    total += len(W)
    extra = ""
    if name.startswith("pqr"):
        apos = sorted({[l for _, l in w].index('A') + 1 for w in W})
        extra = " A-visit numbers %s" % apos
    print("%-12s m=%2d h=%2d g=%2d words=%6d avoiding=%d%s" % (name, m, h, g, len(W), len(av), extra))
    if name == "p2q s=2 t=2": print("   avoiding words:", av)
print("total", total)
