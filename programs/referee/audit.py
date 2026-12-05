# Usage: python3 audit.py exhaustive > exhaustive.json   (M1, M2 and the corrected freeze identity on all small seeds)
#        python3 audit.py windows > windows.json         (the window inequality (W2) for delta = 2; slower)
# Written by the independent referee of reviews/ANS-001-theoremL-delta2.md (an AI model), unchanged below this header.
#
"""Independent checks of D_delta, using literal divisibility of earlier terms.

No code from the author's compute directory is used. All indices are zero based.
"""
import argparse
import itertools
import json
from collections import Counter, defaultdict


def sequence(delta, seed, last):
    a = list(seed)
    for n in range(len(a) - 1, last):
        a.append(sum(a[n] % a[j] == 0 for j in range(n - delta + 1)))
    return a


def omega(n):
    total, p = 0, 2
    while p * p <= n:
        while n % p == 0:
            total += 1
            n //= p
        p += 1
    return total + (n > 1)


def counters(a, v):
    result, count = [], 0
    for x in a:
        count += v % x == 0
        result.append(count)
    return result


def exhaustive():
    stats = Counter()
    witnesses = {}
    for delta in range(5):
        for extra in (0, 1):
            r = delta + extra
            for tail in itertools.product(range(1, 5), repeat=r):
                seed = (1,) + tail
                a = sequence(delta, seed, 120)
                stats[f"sequences_delta_{delta}"] += 1
                visits = defaultdict(list)
                pairs = defaultdict(list)
                equal = Counter()
                for t in range(r, 120):
                    visits[a[t]].append(t)
                    pairs[a[t], a[t + 1]].append(t)
                    if a[t] == a[t + 1]:
                        equal[a[t]] += 1
                assert all(c <= max(delta, 1) for c in equal.values())
                assert all(len(ts) == 1 or ts[-1] - ts[0] < delta
                           for ts in pairs.values())
                stats["M1_M2_sequence_checks"] += 1
                if delta > 2:
                    continue
                for v, ts in visits.items():
                    counter = counters(a, v)
                    proper = [0]
                    for x in a:
                        proper.append(proper[-1] + (x != v and v % x == 0))
                    for i, u in enumerate(ts):
                        for j in range(i + 1, len(ts)):
                            w = ts[j]
                            if proper[w - delta + 1] != proper[u - delta + 1]:
                                continue
                            block = ts[i:j + 1]
                            outputs = [a[t + 1] for t in block]
                            stats[f"freeze_blocks_delta_{delta}"] += 1
                            rhs = outputs[0] + sum(u - delta < t <= w - delta
                                                   for t in block)
                            if rhs != outputs[-1]:
                                witnesses.setdefault("literal_M3", dict(
                                    delta=delta, seed=seed, v=v, times=block,
                                    outputs=outputs, predicted_last=rhs,
                                    prefix=a[:w + 2]))
                            true_delta = sum(a[t] == v for t in range(u - delta + 1,
                                                                       w - delta + 1))
                            assert outputs[-1] == outputs[0] + true_delta
                            if delta <= 1:
                                assert outputs == list(range(outputs[0], outputs[0] + len(block)))
                            else:
                                e0 = int(u > 0 and a[u - 1] == v)
                                es = [e0] + [int(block[k] == block[k - 1] + 1)
                                             for k in range(1, len(block))]
                                corrected = [outputs[0] + k + e0 - es[k]
                                             for k in range(len(block))]
                                assert outputs == corrected
                                missing = outputs[-1] - outputs[0] + 1 - len(set(outputs))
                                assert missing <= 2
    print(json.dumps(dict(stats=stats, witnesses=witnesses), indent=2))


def windows():
    stats = Counter()
    worst = None
    coverage_witness = None
    for r in (2, 3):
        for tail in itertools.product(range(1, 5), repeat=r):
            seed = (1,) + tail
            a = sequence(2, seed, 81)
            stats["sequences"] += 1
            om = [0] + [omega(i) for i in range(1, max(82, max(a) + 1))]
            for v in range(1, max(a) + 1):
                cv = counters(a, v)
                for T in range(r, 80):
                    outputs = []
                    own_ranks = []
                    p = 0
                    for N in range(T + 1, 81):
                        if a[N] == v:
                            outputs.append(a[N + 1])
                            own_ranks.append(cv[N])
                        elif v % a[N] == 0:
                            p += 1
                        interval = set(range(cv[T] + 1, cv[N] + 1))
                        missing = interval.difference(outputs)
                        assert len(missing) <= p + 3
                        stats["set_window_checks"] += 1
                        excess = len(missing) - p
                        if worst is None or excess > worst["excess"]:
                            worst = dict(excess=excess, seed=seed, v=v, T=T, N=N,
                                         P=p, missing=sorted(missing), outputs=outputs[:])
                        missing_own = set(own_ranks).difference(outputs)
                        if len(missing_own) > 4 and coverage_witness is None:
                            coverage_witness = dict(seed=seed, v=v, T=T, N=N,
                                                    missing_own=sorted(missing_own),
                                                    P=p, outputs=outputs[:], prefix=a[:N + 2])
                        for K in range(1, 7):
                            lhs = sum(om[y] < K for y in interval)
                            x = sum(om[y] < K for y in outputs)
                            assert lhs <= p + x + 4
                            stats["low_window_checks"] += 1
    print(json.dumps(dict(stats=stats, worst=worst,
                          coverage_witness=coverage_witness), indent=2))


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("exhaustive", "windows"))
    args = parser.parse_args()
    {"exhaustive": exhaustive, "windows": windows}[args.mode]()
