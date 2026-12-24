# Usage: python3 programs/check_note17.py tables [e ...] (the tables of notes/17; seconds)
#        python3 programs/check_note17.py extra [e ...] (the added families, default e = 22 and 1009; seconds per e)
"""Finite checks for note 17 (Python 3, standard library only).  A local model: NECESSARY conditions only.

E = set of emitters, h = |E|.  A large prime q has exactly tot visits: h deliveries and tot - h free visits.  A family is a
source kq; its j-th visit outputs base + C(q) + (visit counts of the families in deps) + j.  Every emitter delivers
q and then the families, once each, in the listed order; other visits of the families are unlimited.  Outputs must be
multiples of an emitter, and not 8 or 12.  Only the numbers of emitters that have delivered each family matter,
because these sets are nested.  k_f = number of deliveries of family f after the last delivery of q.
A family kq with k fixed is called forcing if k_f >= 2."""
import sys
from functools import lru_cache
sys.setrecursionlimit(1000000)

def fam(names, c0=5, d0=9, m=6):          # name: (base, deps, k is a constant)
    T = {'2q': (4, (), True), 'p0q': (2 + c0, (), True), '2p0q': (4 + c0 + d0, ('2q', 'p0q'), True),
         'p1q': (7, (), True), 'p0p1q': (12 + m, ('p0q', 'p1q'), True), 'q^2': (2, (), False)}
    return [(T[n][0], tuple(names.index(d) for d in T[n][1]), T[n][2]) for n in names]

def allowed(E):
    return lambda y: y not in (8, 12) and any(y % e == 0 for e in E)

def steps(E, tot, F, cq, b, js, ks):      # successors: (cq, b, js, ks, output of 2q or None)
    h, ok = len(E), allowed(E)
    if cq < tot and b[0] < h:
        yield cq + 1, (b[0] + 1,) + b[1:], js, ks, None
    if cq + 1 + h - b[0] <= tot:
        yield cq + 1, b, js, ks, None
    for i, (base, deps, const) in enumerate(F):
        y = base + cq + sum(js[d] for d in deps) + js[i] + 1
        if ok(y):
            js2, out = js[:i] + (js[i] + 1,) + js[i + 1:], y if i == 0 else None
            yield cq, b, js2, ks, out
            if b[i + 1] < b[i]:
                ks2 = ks[:i] + (min(2, ks[i] + 1),) + ks[i + 1:] if const and b[0] == h else ks
                yield cq, b[:i + 1] + (b[i + 1] + 1,) + b[i + 2:], js2, ks2, out

def histories(E, tot, names, **kw):       # {(outputs of 2q, forced?)} over all complete histories; names[0] == '2q'
    F, h = fam(names, **kw), len(E)
    @lru_cache(maxsize=None)
    def go(cq, b, js, ks):
        res = {((), max(ks) >= 2)} if cq == tot and min(b) == h else set()
        for a, b2, j2, k2, y in steps(E, tot, F, cq, b, js, ks):
            sub = go(a, b2, j2, k2)
            res |= sub if y is None else {((y,) + t, f) for t, f in sub}
        return frozenset(res)
    n = len(names)
    return go(0, (0,) * (n + 1), (0,) * n, (0,) * n)

def exists_unforced(E, tot, names, **kw): # is there a complete history without a forcing family?
    F, h = fam(names, **kw), len(E)
    @lru_cache(maxsize=None)
    def go(cq, b, js, ks):
        if cq == tot and min(b) == h:
            return True
        return any(max(s[3]) < 2 and go(*s[:4]) for s in steps(E, tot, F, cq, b, js, ks))
    n = len(names)
    return go(0, (0,) * (n + 1), (0,) * n, (0,) * n)

def lifetimes(E, tot, names, **kw):       # total visits of each family over all complete histories
    F, h, n = fam(names, **kw), len(E), len(names)
    start = (0, (0,) * (n + 1), (0,) * n, (0,) * n)
    seen, todo = {start}, [start]
    while todo:
        for s in steps(E, tot, F, *todo.pop()):
            if s[:4] not in seen:
                seen.add(s[:4]); todo.append(s[:4])
    return [sorted({s[2][i] for s in seen if s[0] == tot and min(s[1]) == h}) for i in range(n)]

def row(tag, H):
    L = sorted({t for t, f in H}); N = sorted({t for t in L if t[0] != 5}); U = sorted({t for t, f in H if not f})
    print('%-34s 2q lists %2d | not (i) %2d | possible without forcing %2d' % (tag, len(L), len(N), len(U)), flush=True)
    return L, N, U

if __name__ == '__main__':
    mode = sys.argv[1] if len(sys.argv) > 1 else 'tables'
    if mode == 'tables':
        A = (3, 4, 5, 7)
        for tot in (4, 5):
            for names, c0s in ((['2q'], (5,)), (['2q', 'p0q'], (4, 5)), (['2q', 'p0q', 'q^2'], (4, 5))):
                for c0 in c0s:
                    r = row('A: %d visits, %s, c0=%d' % (tot, '+'.join(names), c0), histories(A, tot, names, c0=c0))
            print('   lists  ', r[0]); print('   not (i)', r[1]); print('   without forcing', r[2])
        for e in [int(x) for x in sys.argv[2:]] or (11, 13, 17, 19, 22, 23, 1009):
            for names in (['2q'], ['2q', 'p0q'], ['2q', 'p0q', 'q^2']):
                r = row('B: e=%d, %s' % (e, '+'.join(names)), histories(A + (e,), 5, names))
            if e >= 22: print('   lists  ', r[0])
    else:
        for e in [int(x) for x in sys.argv[2:]] or [22, 1009]:
            E = (3, 4, 5, 7, e)
            print('e=%d: total visits of 2q and p0q: %s' % (e, lifetimes(E, 5, ['2q', 'p0q'])))
            print('e=%d: complete history without a forcing family: +2p0q (d0=9) %s, +2p0q (d0=7) %s, +p1q+p0p1q %s' % (e,
                exists_unforced(E, 5, ['2q', 'p0q', '2p0q']), exists_unforced(E, 5, ['2q', 'p0q', '2p0q'], d0=7),
                exists_unforced(E, 5, ['2q', 'p0q', 'p1q', 'p0p1q'])), flush=True)
