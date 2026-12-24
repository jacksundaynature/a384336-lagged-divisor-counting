# Usage: python3 programs/check_note18.py        (Python 3, standard library only; under a second)
"""Finite checks for note 18.  Lists every nondecreasing c_1 <= ... <= c_J <= 5 (J <= 16) such that no output
base + c_j + j is a forbidden value, and such that h deliveries fit: visits j_1 < ... < j_h with c_{j_k} >= k.
For every such history all choices of j_1 < ... < j_h are tried.  The proof in the note does not use this program."""
from itertools import combinations
JMAX = 16

def histories(base, forbidden, h):
    out, stack, deepest = [], [()], 0
    while stack:
        c = stack.pop()
        J = len(c)
        deepest = max(deepest, J)
        if J >= h:
            d = [s for s in combinations(range(J), h) if all(c[i] >= k + 1 for k, i in enumerate(s))]
            if d:
                out.append((c, d))
        if J < JMAX:
            for x in range(c[-1] if c else 0, 6):
                if base + x + J + 1 not in forbidden:
                    stack.append(c + (x,))
    return sorted(out), deepest

def show(tag, base, forbidden, h):
    H, deepest = histories(base, forbidden, h)
    print('%s: %d histories; %s' % (tag, len(H), 'no list is longer than %d' % deepest if deepest < JMAX else 'lists of length %d exist' % JMAX))
    return H

show('Case 1, p0*q, four deliveries ', 7, {8, 11, 12, 13, 16, 17}, 4)
show('Case 2, e = 11, p0*q, five    ', 7, {8, 12, 13, 16, 17, 19}, 5)
show('Case 2, e = 13, p0*q, five    ', 7, {8, 11, 12, 16, 17, 19}, 5)
for c, d in show('Case 3, e = 17, 2q, five      ', 4, {8, 11, 12, 13, 16, 19}, 5):
    print('   c =', c, ' outputs', tuple(4 + x + j + 1 for j, x in enumerate(c)), ' choices of deliveries', len(d),
          ' at least two deliveries at c = 5:', all(sum(c[i] == 5 for i in s) >= 2 for s in d))
# controls: without the value 16 the first three cases are possible
show('control: Case 1 without 16    ', 7, {8, 11, 12, 13, 17}, 4)
show('control: e = 11 without 16    ', 7, {8, 12, 13, 17, 19}, 5)
show('control: e = 13 without 16    ', 7, {8, 11, 12, 17, 19}, 5)
