# 18. At least one of 8, 12 and 16 occurs infinitely often in A384336

| | Statement | Status (2026-12-24) |
|---|---|---|
| **Theorem G** | At least one of 8, 12 and 16 occurs infinitely often in OEIS A384336. | **Lean**: `FactorCounting.Slow.eight_twelve_or_sixteen` (`reviews/ANS-544`: Lean statement and proof route: correct; the referee did not rebuild the files; for a separate rebuild see "Building the Lean code" in the README). Paper proof: 1 AI referee (`reviews/ANS-539`: proved, no error or gap found) |

The theorem does not say which of the three values it is. "8 or 12" is still open (note 17), and so is each of the three
values alone. Theorem G does not follow directly from "7 or 12" (note 16) or from "5 or 16" (note 12), because 7 and 5 are not in
its list.

**Provenance.** Claude (an AI system made by Anthropic) found the statement and the proof and wrote the program and this note.
The method is that of notes 16 and 17, which includes repairs by OpenAI Codex. Codex (a different AI model) refereed the paper proof
in this text (`reviews/ANS-539`) and the Lean files (`reviews/ANS-544`). After the first report we added the paragraph "Lean" and changed the status line, this paragraph, the remarks on other work in §4 and a few sentences
of explanation in §§2, 3 and 5; the mathematics is unchanged. No human has checked any of this.

**Lean.** `eight_twelve_or_sixteen` in `lean/Landing/LFifthMain.lean`, for the official sequence, without hypotheses.
Axioms: propext, Classical.choice, Quot.sound. The proof follows this note, with these differences:
- For p₀q it uses three of the deliveries, those with the largest C(q), and for 2q it uses four.
- In §3(a) it also counts the outputs equal to 8, so it does not use there that 8 is forbidden.
- In §3 it compares with C_N(7) − 2 and C_N(17) − 2 instead of C_N(7) and C_N(17).

## 0. Notation and inputs

Notation, emitters, deliveries, last outputs f_d and the inputs (K1)–(K4) are those of note 16 §0. A *visit* of x is a position
t with a(t) = x, and its output is a(t+1). U, V, Z are the counts of 3, 4, 5 up to N. A value is *forbidden* if it occurs only
finitely often. The proof also uses:
- **Theorem B** (note 16): 7 or 12 occurs infinitely often.
- **Theorem D** (note 17): if 8 and 12 both occur finitely often, then infinitely many primes have exactly five visits.

For a source kq with k fixed and q a large prime, let c_j be C(q) at the j-th visit of kq, and y_j the output there. So
c_1 ≤ c_2 ≤ …. Every emitter delivers q before kq. So if h emitters deliver kq, at visits j_1 < … < j_h, then c_{j_i} ≥ i
and j_i ≥ i.

## 1. Structure

Assume that 8, 12 and 16 all occur finitely often. We derive a contradiction.
- By Theorem B, 7 occurs infinitely often. So 3, 4, 5 and 7 are emitters. The j-th visit of a prime outputs j + 2 for all but
  finitely many positions, so f_d(t) = C_t(d) + 2 for a prime emitter d, and (K1) holds for it with the same proof.
- The sixth visit of a prime outputs 8. So every large prime has at most five visits. Every emitter delivers every large
  prime, so there are at most five emitters.
- By Theorem D, infinitely many primes have exactly five visits.
- If one of the primes 11, 13, 17, 19 occurs infinitely often, it is an emitter, since its only proper divisor is 1. So at most
  one of these four does. If one does, call it e. Then the emitters are exactly 3, 4, 5, 7, e, and every large prime has exactly
  five visits, all of them deliveries.

So one of these cases holds:
- **Case 1.** 11, 13 and 17 are forbidden.
- **Case 2.** e = 11 or e = 13. The other one is forbidden, and so are 17 and 19.
- **Case 3.** e = 17. Then 11, 13 and 19 are forbidden.

The values 8, 12 and 16 are forbidden in all cases. As in note 16 §1, all visits of q and kq come after the last occurrences of the
finitely many forbidden values that we use, if q is large.

## 2. Cases 1 and 2: the source p₀q

Fix a large prime p₀ with exactly five visits, and let q be a much larger prime. Then all visits of p₀q come after the last
visit of p₀, so y_j = 2 + 5 + c_j + j = 7 + c_j + j, and 0 ≤ c_j ≤ 5. The tables list the values of c_j for which y_j is not
forbidden. Rows 6 and 7 are not needed in Case 1, so they are left out there.

| j | Case 1 (8, 11, 12, 13, 16, 17 forbidden) | e = 11 (8, 12, 13, 16, 17, 19 forbidden) | e = 13 (8, 11, 12, 16, 17, 19 forbidden) |
|---|---|---|---|
| 1 | 1, 2 | 1, 2, 3 | 1, 2, 5 |
| 2 | 0, 1, 5 | 0, 1, 2, 5 | 0, 1, 4, 5 |
| 3 | 0, 4, 5 | 0, 1, 4, 5 | 0, 3, 4, 5 |
| 4 | 3, 4 | 0, 3, 4 | 2, 3, 4 |
| 5 | 2, 3 | 2, 3 | 1, 2, 3 |
| 6 | | 1, 2, 5 | 0, 1, 2, 5 |
| 7 | | 0, 1, 4 | 0, 1, 4 |

**Case 1.** The four emitters 3, 4, 5, 7 deliver p₀q (there may be a fifth emitter, which we do not use). So there are at least
four visits, and at least three visits with c ≥ 2. From c_1 ≥ 1 we get c_2 ∈ {1, 5}. Since c_4 ≤ 4, c_2 = 1, and so c_1 = 1.
Then c_3 ∈ {4, 5}, and c_3 ≤ c_4 ≤ 4 gives c_3 = c_4 = 4. A fifth visit would need c_5 ≥ 4, but c_5 ≤ 3. So there are exactly four
visits, and only two of them have c ≥ 2. This is a contradiction.

**Case 2.** Now five emitters deliver p₀q. So there are at least five visits, and at least two visits with c ≥ 4.
- *e = 11.* Since c_4 ≥ c_1 ≥ 1, c_4 ∈ {3, 4}. Since c_5 ≤ 3, c_4 = c_5 = 3.
- *e = 13.* Since c_3 ≥ c_1 ≥ 1, c_3 ≥ 3. Since c_5 ≤ 3, c_3 = c_4 = c_5 = 3.

In both cases a sixth visit has c_6 ≥ 3, so c_6 = 5, and a seventh visit would need c_7 = 5, which is not in the table. So
c ≥ 4 holds at most once, at visit 6. This is a contradiction.

## 3. Case 3: the source 2q

Here the emitters are 3, 4, 5, 7, 17, every large prime has exactly five visits, and 8, 11, 12, 13, 16, 19 are forbidden.

**Lemma.** For every large prime q:
- **(i)** the first three visits of 2q come before the first visit of q, and output 5, 6, 7;
- **(ii)** two of the five deliveries of 2q happen when C(q) = 5, that is, after the last visit of q.

*Proof.* For 2q, y_j = 4 + c_j + j. The values of c_j ≤ 5 for which y_j is not forbidden are:

| j | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---|---|---|---|---|---|---|---|
| c_j | 0, 2, 3 | 1, 2 | 0, 1, 5 | 0, 4, 5 | 3, 4 | 2, 3, 5 | 1, 2, 4, 5 | 0, 1, 3, 4 |

Let j_1 < … < j_5 be the deliveries, so c_{j_i} ≥ i, and there are at least five visits. Since c_4 ≥ 1, c_5 ∈ {1, 5}.
- *c_5 = 5.* Then a seventh visit would need c_7 = 5, which is not in the table. So there are at most six visits. Since c_4 ≤ 2,
  c ≥ 3 holds only at visits 5 and 6. But j_3, j_4, j_5 are three visits with c ≥ 3, a contradiction.
- So c_5 = 1, and c_j ≤ 1 for j ≤ 5. So j_2, j_3, j_4, j_5 are at least 6, and there are at least nine visits. Then
  1 ≤ c_6 ≤ c_7 ≤ 4 gives c_6 = c_7 = 4. Next c_8 ≥ 4 gives c_8 = 5, and so c_9 = 5. A tenth visit would need c_10 = 5, which is
  not in the table. So there are exactly nine visits, and j_2, j_3, j_4, j_5 are 6, 7, 8, 9. The last two have C(q) = 5. This
  is (ii).
- Finally c_3 ≤ c_5 = 1 gives c_3 = 0, and so c_1 = c_2 = c_3 = 0. The outputs are 5, 6, 7. This is (i). ∎

**(a) The smallest count is small.** Let ℓ_N be the minimum of C_N(d) over d ∈ {3, 4, 5, 7, 17}, and let p < q be large primes
≤ ℓ_N. By (K1), both have received their five deliveries by position N − 1, and they have no other visits. If the first visit of
pq came after all these visits, it would output 3 + 5 + 5 = 13, which is forbidden. So it comes before the last of them, and its
output is at a position ≤ N. That output is 3 + C(p) + C(q) ≤ 12, and it is not 8, 11 or 12. So it is one of 3, 4, 5, 6, 7, 9, 10.
Different pairs {p, q} give different positions. This is the situation of note 17 §3(a), and in the same way (K2) and (K3) give

    ℓ_N = O(√U log² U).                                                         (1)

**(b) 3, 4, 5 and 7 are fast.** Let q ≤ U_N be a large prime. By (K1), 3 has delivered q by position N − 1, so the first visit of
q is at a position ≤ N. By (i), the first and the third visit of 2q come before it. So their outputs, 5 and 7, are at positions
≤ N. Different q give different positions. Hence Z = C_N(5) ≥ π(U) − O(1) and C_N(7) ≥ π(U) − O(1). By (K2),
V + 3 ≥ π(min(U, Z)). So for some c > 0 and all large N,

    min(C_N(3), C_N(4), C_N(5), C_N(7)) ≥ c·U / log² U.                         (2)

By (1) and (2), for large N the minimum ℓ_N is C_N(17), and the left side of (2) divided by C_N(17) tends to infinity.

**(c) Contradiction.** Let q be a large prime, and let t be the position with a(t) = 17 and a(t+1) = q. So f_17(t) = q, and
t → ∞ as q → ∞. Since f_d − C(d) is constant for each emitter d, (b) at N = t shows that each of f_3(t), f_4(t), f_5(t), f_7(t)
is larger than 2 f_17(t) = 2q, if q is large. So each of 3, 4, 5, 7 has delivered 2q, and these four visits of 2q are at positions ≤ t. Position t + 1 is a
visit of q, and q has five visits in total. So C(q) ≤ 4 at all these four deliveries. Then at most one delivery of 2q, the one by
17, has C(q) = 5. This contradicts (ii). ∎

## 4. Remarks

- *Where 16 is used.* For p₀q the value 16 excludes c_4 = 5, c_5 = 4 and c_6 = 3. Without it, the tables of §2 allow histories
  that satisfy all the conditions used there (finite computation, §5). In Case 3 it excludes c_7 = 5 and c_8 = 4. So this
  argument does not prove "8 or 12". It does not show that "8 or 12" is false.
- *Theorem D is needed only to choose p₀* in Case 1.
- We found no earlier statement of Theorem G in this repository, nor in limited searches on 2026-12-24: the OEIS entry, arXiv,
  DataCite, one web search, and GitHub (repository names, and issues and pull requests that contain "A384336"). The GitHub search
  found six Left to Solve pull requests about the sequence. We searched their A384336 files for statements that
  8, 12 or 16 occurs infinitely often. The only one is in [#250866](https://github.com/lefttosolve2/open-math-agents/pull/250866) (by
  @ZedingZhang): it derives that 8 does, assuming among other things that infinitely many primes are visited exactly twice. That
  assumption is false, because 3, 4 and 5 each deliver every large prime. We make no priority claim.
- One of those pull requests, [lefttosolve2/open-math-agents#281431](https://github.com/lefttosolve2/open-math-agents/pull/281431) (by @Valdemar1703, opened on
  2026-12-13, not merged when we read it), has a Lean proof that 7 occurs infinitely often. We built the Lean
  file together with our proof of its hypothesis, and it compiles (`records/pr281431-build/README.md`). A paper version of its argument is note 19; one AI referee checked it (`reviews/ANS-549`: proved). That result could replace the use
  of Theorem B in §1, but nothing here depends on it. Theorem G does not follow from it, since 7 is not in the list.

## 5. Finite checks (not part of the proof)

`python3 programs/check_note18.py` lists all nondecreasing c (up to length 16) that satisfy the conditions named in §§2–3, with
all choices of the deliveries. It finds none in Case 1 and in Case 2, and in all four searches with 16 forbidden no
list reaches length 16. In Case 3 it finds exactly one, c = (0, 0, 0, 1, 1, 4, 4, 5, 5) with outputs
(5, 6, 7, 9, 10, 14, 15, 17, 18), and (ii) holds for both choices of the deliveries. The referee ran this program and also wrote a separate one; the two agree (`reviews/ANS-539`).
