#!/usr/bin/env python3
"""Case list of note 21, Section 4 (A384336, assuming 8 is finite).  Usage: python3 programs/check_note21.py

At a good point s, D = D(s) is one of: {3}; {3, 4}; {3, 4, 5} together with further elements
that are not multiples of 3, 4 or 5 (Lemma F).  r = |D| <= 5, and r = 5 only if 7 is in D (Lemma K).
A random pair pq gives r consecutive outputs y, ..., y + r - 1 with y = 3 + sigma,
2k <= sigma <= 10, where k = number of emitters in D (Lemma P).  Each output must be a multiple of
an element of D and must not be 8.  Here 3, 4 and every prime element count as emitters; a composite
element is counted as a non-emitter, which only weakens the lower bound for sigma.
Further elements are taken from 7..LIMIT; elements above 17 divide no output, since outputs are <= 17.
The program prints every D (up to LIMIT) for which some sigma gives an admissible run."""
from itertools import combinations

LIMIT = 100
def isprime(n): return n > 1 and all(n % d for d in range(2, int(n ** 0.5) + 1))
def emitters(D): return sum(1 for d in D if d == 4 or isprime(d))
def runs(D):
    k = emitters(D)
    return [sigma for sigma in range(2 * k, 11)
            if all(v != 8 and any(v % d == 0 for d in D) for v in range(3 + sigma, 3 + sigma + len(D)))]

cands = [g for g in range(7, LIMIT + 1) if g % 3 and g % 4 and g % 5]
cases = [(3,), (3, 4)] + [(3, 4, 5) + X for m in range(3) for X in combinations(cands, m)]
checked = surviving = 0
for D in cases:
    if len(D) == 5 and 7 not in D: continue          # Lemma K
    checked += 1
    s = runs(D)
    if s:
        surviving += 1
        print("D =", D, " emitters:", emitters(D), " admissible sigma:", s, " outputs:",
              [list(range(3 + x, 3 + x + len(D))) for x in s])
print(f"{checked} sets D checked (further elements up to {LIMIT}); {surviving} admit a run.")
