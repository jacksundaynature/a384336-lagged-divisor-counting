# Self-check: what is proved, what is numerical, what is hypothesis, and what failed

> Public-export note: working notes written by AI instances (Claude, made by Anthropic), not refereed by a human.
> Statements machine-checked since are marked **[Lean]**. The README gives the current status of every result.

## 1. Independent programs

The checks use code written separately from the statistics programs: brute-force recounting and no incremental
counters.
- `../programs/selfcheck.py`: Lemmas M1 and M2 on 60 random seeds, δ = 0..4, N = 2500 and 6000.
- `../programs/selfcheck_runs.py`: Lemma M3 on 25 random seeds, δ = 0..4, N = 1500.
- `selfcheck_runs.py` imports `gen` from `selfcheck.py`, so running it also re-runs the M1/M2 check; that output
  is harmless.

| claim | label | result of the attack |
|---|---|---|
| M1: #{t : a(t) = a(t+1) = x} ≤ max(δ, 1) | proved (02_model §3) | **First version wrong.** I first wrote "≤ δ (none for δ = 0)". The program found 12 counterexamples for δ = 0 with count 1; the proof gives max(δ, 1). Corrected. After the correction: 0 failures in 120 runs. |
| M2: pair repeats only with w − u < δ | proved | 0 failures. The only repeats in the large runs (dlag_check.c, N = 3e6) are the seed pair (a(0), a(1)), which is not produced by the recurrence. The lemma is stated for u ≥ r. |
| M3: run outputs consecutive (δ ≤ 1), ≤ 2 skips (δ = 2) | proved (later found wrong as stated by an independent referee, reviews/ANS-001-theoremL-delta2.md §3; corrected to (F), (F2) in 02_model) | 0 violations (the random tests did not hit the left-boundary and incomplete-list cases). The maximum number of skips in one run is 0, 0, 1 for δ = 0, 1, 2 and 6, 7 for δ = 3, 4, consistent with §4 of 02_model. |
| A384336 = D_1 with seed (1, 2) | checked | the first 20 terms match the OEIS prefix 1, 2, 1, 1, 2, 4, 5, 3, 3, 4, … |
| Theorem L (a), δ = 1 | proved by adaptation (03 §2); since then **Lean** for seed (1, 2) (05_lean_delta1.md) | numerically consistent (N = 1e7, dlag_miss.c): no value in [4, max/8] is missing; value 3 is visited 7574 times by 3e6. A numerical check cannot test the NoRec-contradiction steps (2.1–2.8), because NoRec is false. |
| Theorem L (b), δ = 2 | proved by adaptation; **step 2.7(b) needs a referee** (later: the independent referee found that the first version was not a proof; repaired in 03 §3) | numerically consistent: least missing value ≥ 4 is 0.20·max at 1e7; only the floor value 3 is never seen |
| Abstract toy (b): gaps 1, 3 with δ = 3 miss all odd values | proved (computation) | reproduced by a 3-line script |
| δ ≥ 3: close repeats at distance 2 are unbounded per value | numerical (closerep.c) | 24, 40, 68 at N = 1e6, 3e6, 1e7. Growing, but not proved unbounded. |

## 2. Classification of every claim in 01–03

**Proved (complete argument written in these notes):**
- Lemmas M1, M2, M3 and the abstract renewal toy (02_model.md).

**Machine-checked (Lean, added after this self-check):**
- Theorem L (a) for δ = 1, seed (1, 2), every divisor map, parts (i) and (ii). Main consequence: A384336.R1.H1
  (03_theorem.md, 05_lean_delta1.md).

**Proved by adaptation, not yet refereed:**
- Theorem L (b) for δ = 2, g = id. Weakest step: the 2.7(b) replacement. (Its justification was false; it was
  replaced by the inequality (W2) after reviews/ANS-001-theoremL-delta2.md.)
- Theorem L′, a conditional sketch.

**Numerical (range stated where used):**
- all D_δ statistics (N ≤ 1e7);
- the close-repeat growth;
- A384336 coverage of [4, max/8] at 1e7.

**Hypothesis:**
- Hypotheses A, B, C of 01_wall.md §3. They fit the table, but they are a classification of our own experience.
  They do not predict anything new beyond Theorem L.
- (D_h) for δ ≥ 3 in its "minimal classes only" form.

**Quoted, not re-proved:**
- the A124056 machinery, cited from 08b and Lean;
- the literature rows of 01_wall §2.2. EKG was seen in its abstract and summary only. The van Eck proof was not read
  (MathWorld cites it). The Kurzweil/Chaika and Velani et al. rows come from search abstracts. MathOverflow was not
  searched.

## 3. What did not work (recorded as part of the result)

1. **Simpler minimal models fail.** Every candidate simpler than D_δ either is trivial or degenerates:
   - equal-value lag counts (lag.c);
   - counts by ≤, <, strict divisibility, or {1, x} (rel.py, toy.py).
   The wall seems to need both the arithmetic confinement and the density lemma, so no "toy without arithmetic"
   reproduces it. The abstract renewal toy isolates only the skip mechanism, not the landing problem.
2. **Theorem L decides exactly one catalogue item** (A384336.R1.H1). For every other open item, the missing
   condition is the self-reading counter structure itself (01_wall §3, 03 §5). No general theorem of the form
   "self-referential and X ⇒ every value appears" that we could prove covers a sequence without a self-reading
   counter.
3. **The landing frequency is not captured.** None of the conditions (U), (G), (P), (S) yields a rate. The open
   quantitative problems (A124056 MO (2), the frequency of 1 in mo-396438, the frontier) are untouched by this
   study.
4. **Literature.** I found no landing theorem for a single specified orbit of a mixing-like self-referential system
   into a sparse non-residue target. The shrinking-target literature is either almost-every (mixing) or rotations
   (exact structure).
5. **Prior work for A384336.R1.H1.** When this was written, the LtS repository contained the statement and R1 but
   no proof of H1. Our Lean proof was later submitted to LtS as PR #195846.
