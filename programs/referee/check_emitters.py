#!/usr/bin/env python3
# Usage: python3 check_emitters.py [--terms 200000] [--literal-terms 3000]   (writes check_results.json to the current folder)
# Written by the independent referee of reviews/ANS-002-E5-equivalence.md (an AI model), unchanged below this header.
#
"""Independent finite checks from the one-based definition of A384336.

No project implementation is imported. Infinite recurrence and W_r are not
inferred from finite data. Run: python3 check_emitters.py --terms 200000
"""

import argparse
import bisect
import collections
import json
import math
from pathlib import Path


def divisors(x):
    result = []
    for d in range(1, math.isqrt(x) + 1):
        if x % d == 0:
            result.append(d)
            if d * d != x:
                result.append(x // d)
    return result


def literal_sequence(n):
    a = [None, 1, 2]
    for i in range(3, n + 1):
        a.append(sum(a[i - 1] % a[j] == 0 for j in range(1, i - 1)))
    return a


def grouped_sequence(n):
    a = [None, 1, 2]
    earlier = collections.Counter({1: 1})
    for i in range(3, n + 1):
        current = a[i - 1]
        a.append(sum(earlier[d] for d in divisors(current)))
        earlier[current] += 1
    return a


def prime(x):
    return x >= 2 and all(x % d for d in range(2, math.isqrt(x) + 1))


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--terms', type=int, default=200000)
    parser.add_argument('--literal-terms', type=int, default=3000)
    args = parser.parse_args()
    n = args.terms
    a = grouped_sequence(n + 1)
    literal_n = min(args.literal_terms, n + 1)
    assert literal_sequence(literal_n) == a[:literal_n + 1]
    positions = collections.defaultdict(list)
    for i in range(1, n + 1):
        positions[a[i]].append(i)

    def before(d, i):
        return bisect.bisect_left(positions.get(d, []), i)

    def between(d, i, j):
        pp = positions.get(d, [])
        return bisect.bisect_left(pp, j) - bisect.bisect_right(pp, i)

    counts = collections.Counter()
    unrestricted_e2_failures = []
    initial_output_collisions = []
    e3_examples = []
    all_divisors = {v: divisors(v) for v in positions}
    for v, pp in sorted(positions.items()):
        dd = all_divisors[v]
        previous_outputs = {}
        for i in pp:
            y = a[i + 1]
            if y in previous_outputs:
                initial_output_collisions.append([v, previous_outputs[y], i, y])
            previous_outputs[y] = i
            if i >= 2:
                assert y == sum(before(d, i) for d in dd)
                counts['definitional_successor'] += 1
            if v >= 3:
                assert y == 3 + 2 * (v % 2 == 0) + sum(before(d, i) for d in dd if d >= 3)
                counts['late_successor_identity'] += 1
            if v > 2 and len(dd) == 2:
                assert y == 3 + before(v, i)
                counts['prime_successor'] += 1
            root = math.isqrt(v)
            if root * root == v and prime(root):
                assert y == 3 + before(root, i) + before(v, i)
                counts['square_successor'] += 1
            if v == 4:
                assert y == 5 + before(4, i)
                counts['four_successor'] += 1
        for i, j in zip(pp, pp[1:]):
            rhs = sum(between(d, i, j) for d in dd if d < v)
            lhs = a[j + 1] - a[i + 1] - 1
            if lhs != rhs:
                unrestricted_e2_failures.append([v, i, j, lhs, rhs])
            if i >= 2:
                assert a[j + 1] >= a[i + 1] + 1
                assert lhs == rhs
                counts['E1_E2_consecutive_pairs'] += 1
        if v >= 3:
            i, j = pp[0], pp[-1]
            skips = a[j + 1] - a[i + 1] - (len(pp) - 1)
            proper_visits = sum(between(d, i, j) for d in dd if 3 <= d < v)
            assert skips == proper_visits
            counts['E3_finite_skip_identity_values'] += 1
            if len(dd) == 2 or v == 4:
                assert skips == 0
                counts['prime_or_four_no_skips_values'] += 1
            if v in (3, 4, 5, 6, 7, 8, 9, 12, 24, 36):
                e3_examples.append(dict(value=v, visits=len(pp), skips=skips,
                                        first_visit=i, last_visit=j,
                                        first_output=a[i + 1], last_output=a[j + 1]))

    assert unrestricted_e2_failures == [[1, 1, 3, -2, 0]]
    assert initial_output_collisions == [[1, 1, 4, 2]]
    early_successor_failures = []
    for i in range(1, 6):
        v = a[i]
        rhs = 3 + 2 * (v % 2 == 0) + sum(before(d, i) for d in divisors(v) if d >= 3)
        if a[i + 1] != rhs:
            early_successor_failures.append(dict(index=i, value=v, actual=a[i + 1], claimed=rhs))
    assert len(early_successor_failures) == 5
    checkpoints = sorted({t for t in (100, 1000, 10000, n) if t <= n})
    slot_counts = []
    small_counts = []
    for t in checkpoints:
        seen = {v: bisect.bisect_right(pp, t) for v, pp in positions.items() if pp[0] <= t}
        outputs = {v: {a[i + 1] for i in positions[v][:seen[v]]} for v in seen if v >= 3}
        cases = 0
        for b in range(13):
            targets = []
            p = b + 6
            while len(targets) < b + 1:
                if prime(p):
                    targets.append(p)
                p += 1
            for v, yy in outputs.items():
                pi = sum(seen.get(d, 0) for d in all_divisors[v] if 3 <= d < v)
                if pi <= b and max(yy) >= targets[-1]:
                    assert yy.intersection(targets)
                    cases += 1
        slot_counts.append(dict(N=t, B_range=[0, 12], qualifying_cases=cases))
        for vbound in range(3, 41):
            p_count = sum(v >= 3 and a[positions[v][0] + 1] <= vbound for v in seen)
            lhs = sum(seen.get(y, 0) for y in range(3, vbound + 1))
            rhs = 5 + (vbound - 2) * p_count
            assert lhs <= rhs
            counts['lemma_6_5_finite_inequalities'] += 1
            if vbound == 3:
                small_counts.append(dict(N=t, V=3, lhs=lhs, P=p_count, rhs=rhs))

    report = dict(
        indexing='one-based; visits through N, with a(N+1) generated for their successors',
        N=n, literal_crosscheck_terms=literal_n, first_20_terms=a[1:21],
        maximum_value=max(a[1:n + 1]), distinct_values=len(positions),
        checks=dict(counts),
        unrestricted_E2_failures=unrestricted_e2_failures,
        unrestricted_output_collisions=initial_output_collisions,
        unrestricted_6_4_identity_failures=early_successor_failures,
        E3_examples=e3_examples,
        total_visits_to_3=len(positions[3]),
        slot_checks=slot_counts, lemma_6_5_examples=small_counts,
        status='All corrected finite identities passed; no infinite-recurrence claim is tested.'
    )
    print(json.dumps(report, indent=2))
    Path('check_results.json').write_text(json.dumps(report, indent=2) + '\n')


if __name__ == '__main__':
    main()
