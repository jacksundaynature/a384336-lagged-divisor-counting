> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the paper proof of Theorem G of note 18: at least one of 8, 12 and 16 occurs infinitely often in A384336. The line references are to the text that the referee read. The published text is `notes/18_eight_twelve_sixteen.md`; after the report its status line, provenance, the paragraph "Lean", the remarks on other work in §4 and a few sentences of explanation were added or changed, so line numbers differ. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The referee's own program `independent_audit.py` and its output are not included; `check_note18.py` is published in `programs/`, without its recorded output. The searches of section 8 did not find some related pull requests; see note 18 §4.

**Referee report**

**Verdict: PROVED.** Theorem G follows from Theorems B and D and inputs (K1)–(K4). The hand proof is valid; exhaustive computation is unnecessary. I found no mathematical **GAP** or **WRONG** step.

References below are line numbers in the supplied `18_eight_twelve_sixteen.md`.

**1. Structure and exhaustive case split — CORRECT (lines 28–44).**

Assume that 8, 12 and 16 each occur finitely often. Theorem B forces 7 to occur infinitely often. Therefore 3, 4, 5 and 7 are emitters.

For sufficiently large primes, the sixth visit would output 8, so their lifetime visit counts are at most five. Every emitter delivers every sufficiently large prime, at distinct positions. Consequently there are at most five emitters.

In particular, at most one of 11, 13, 17 and 19 can occur infinitely often: each recurring prime is itself an emitter, and two would give at least six emitters. If one occurs infinitely often, the five emitters exhaust every sufficiently large prime’s lifetime visits.

The displayed three cases are exhaustive:

| Emitter situation | Case in the draft |
|---|---|
| No fifth emitter | Case 1 |
| Fifth emitter \(e=19\) | Case 1 |
| Fifth emitter \(e\ge22\) | Case 1 |
| Fifth emitter \(e=11\) or \(13\) | Case 2 |
| Fifth emitter \(e=17\) | Case 3 |

To justify the listed possibilities, an additional emitter cannot be divisible by 3, 4, 5 or 7. The admissible values below 22 are exactly 11, 13, 17 and 19. More directly, Case 1 requires only that 11, 13 and 17 be finite, so it already includes every situation in which none of those three recurs.

The use of a single cutoff for finitely many forbidden values is valid. Since \(a(t)\le t\), taking the source value sufficiently large places all its visits, and hence their successor positions, beyond that cutoff.

**2. The source \(p_0q\) and Cases 1–2 — CORRECT (lines 48–72).**

Theorem D supplies an arbitrarily large prime \(p_0\) with exactly five lifetime visits. Fix such a prime, and let \(T\) be its last visit position. Choose a distinct prime \(q\) sufficiently large that \(p_0q>T\), as well as beyond the other required cutoffs. Every visit of \(p_0q\) then occurs after \(T\).

Thus (K4) gives
\[
y_j=2+C(p_0)+C(q)+j=7+c_j+j.
\]
The bound \(0\le c_j\le5\) follows from finiteness of 8 for sufficiently large \(q\). It does not require \(q\) itself to have exactly five visits.

For \(h\) selected emitter deliveries, ordered by their positions,
\[
j_1<\cdots<j_h,\qquad c_{j_i}\ge i.
\]
Indeed, every corresponding emitter delivers \(q\) before delivering \(p_0q\).

In Case 1, four deliveries require at least three distinct visits with \(c\ge2\). The table and monotonicity force
\[
(c_1,c_2,c_3,c_4)=(1,1,4,4),
\]
and exclude a fifth visit. There are only two visits with \(c\ge2\), a contradiction.

In Case 2, five deliveries require at least two distinct visits with \(c\ge4\).

- For \(e=11\), the table forces \(c_4=c_5=3\).
- For \(e=13\), it forces \(c_3=c_4=c_5=3\).

In either case, any sixth visit has \(c_6=5\), and a seventh is impossible. Hence at most one visit has \(c\ge4\), again a contradiction.

Theorem D is needed to choose \(p_0\) only in Case 1, as stated at line 125. In Case 2, every sufficiently large prime already has exactly five visits.

**3. The local \(2q\) lemma — PROVED (lines 76–95).**

Here
\[
E=\{3,4,5,7,17\},\qquad
y_j=4+c_j+j,
\]
and the forbidden outputs are \(8,11,12,13,16,19\).

There are five deliveries, so at least five visits. The fourth-row restriction gives \(c_4\ge1\), and monotonicity with the fifth row yields
\[
c_5\in\{1,5\}.
\]

If \(c_5=5\), a seventh visit would have \(c_7=5\), which is forbidden by its row. Thus there are at most six visits. Since \(c_4\le2\), only visits 5 and 6 could have \(c\ge3\). But the third, fourth and fifth deliveries require three distinct such visits. This is impossible.

Therefore \(c_5=1\). The second through fifth deliveries must occur at ranks at least 6, forcing at least nine visits. The table now gives
\[
c_6=c_7=4,\qquad c_8=c_9=5.
\]
A tenth visit is impossible. Consequently the delivery ranks are
\[
j_2,j_3,j_4,j_5=6,7,8,9.
\]
The final two deliveries occur with \(C(q)=5\), proving (ii).

Finally, \(c_3\le c_5=1\), while the third row allows only \(0,2,3\). Hence
\[
c_1=c_2=c_3=0,
\]
and the first three outputs are \(5,6,7\), all before the first visit of \(q\). This proves (i).

**4. Pair bound with 13 forbidden — CORRECT (lines 97–103).**

The argument from Theorem D applies with the stated change.

Let
\[
\ell_N=\min_{d\in E}C_N(d).
\]
For sufficiently large primes \(p<q\le\ell_N\), (K1) ensures that all five deliveries to each prime have landed by position \(N-1\). These deliveries exhaust their lifetime visits.

The first visit of \(pq\) cannot follow their joint completion: its output would be
\[
3+5+5=13,
\]
which is forbidden. Therefore its successor lies within horizon \(N\), and at that first visit
\[
3+C(p)+C(q)\le12.
\]
Excluding 8, 11 and 12 leaves exactly
\[
\{3,4,5,6,7,9,10\}.
\]
Distinct unordered prime pairs give distinct source positions and hence distinct successor positions. Thus, for a fixed constant \(K\),
\[
\binom{\max\{\pi(\ell_N)-K,0\}}2
\le U+V+Z+C_N(6)+C_N(7)+C_N(9)+C_N(10).
\]

By (K2),
\[
V,Z=O(U\log U).
\]
The proper-divisor counts needed for (K3) are
\[
P_N(6)=5+U,\quad P_N(7)=3,\quad
P_N(9)=3+U,\quad P_N(10)=5+Z.
\]
Consequently,
\[
C_N(6),C_N(7),C_N(9)=O(U\log U),
\qquad
C_N(10)=O(U\log^2U).
\]
The right side is therefore \(O(U\log^2U)\). Prime-counting inversion gives
\[
\boxed{\ell_N=O(\sqrt U\,\log^2U).}
\]

There is no new horizon problem or missing counted value.

**5. Lower bounds, including the count of 7 — CORRECT (lines 105–112).**

For every sufficiently large prime \(q\le U_N\), emitter 3 has delivered \(q\) by position \(N-1\). By the lemma, the first and third visits of \(2q\) precede the first visit of \(q\), and output 5 and 7 respectively.

Their successor positions are within horizon \(N\). Distinct primes give distinct source values \(2q\), so the corresponding output positions are distinct. Hence
\[
Z\ge\pi(U)-O(1),\qquad
C_N(7)\ge\pi(U)-O(1).
\]
In particular, the lower bound for 7 uses a compulsory third visit, whose output is always 7 in this case.

Using (K2),
\[
V+3\ge\pi(\min(U,Z)),
\]
and therefore
\[
\boxed{\min(U,V,Z,C_N(7))\gg \frac{U}{\log^2U}.}
\]

Since
\[
\frac{U/\log^2U}{\sqrt U\,\log^2U}
=\frac{\sqrt U}{\log^4U}\longrightarrow\infty,
\]
eventually \(\ell_N=C_N(17)\), and
\[
\frac{\min(U,V,Z,C_N(7))}{C_N(17)}
\longrightarrow\infty.
\]
Both conclusions at line 112 follow.

**6. Final timing argument — CORRECT (lines 114–118).**

Let \(t\) be the source position where 17 delivers a sufficiently large prime \(q\):
\[
a(t)=17,\qquad a(t+1)=q,\qquad f_{17}(t)=q.
\]
These times tend to infinity with \(q\). Because each emitter’s frontier differs from its count by a constant, the preceding separation implies
\[
f_d(t)>2q\qquad(d=3,4,5,7)
\]
for sufficiently large \(q\).

For precision, let \(s_d\le t\) be the source position where \(d\) delivered \(2q\). Since \(a(t)=17\ne d\), actually \(s_d<t\), so its landing position
\[
r_d=s_d+1
\]
satisfies \(r_d\le t\).

There is still a visit of \(q\) at position \(t+1\). Since \(q\) has exactly five lifetime visits,
\[
C_{r_d}(q)\le4
\]
at each of those four deliveries of \(2q\). Only the delivery by 17 could therefore occur with \(C(q)=5\).

The local lemma requires two such deliveries. This contradiction completes the paper proof of Theorem G.

**7. Independent enumeration — NUMERICAL, with ranges stated.**

I wrote `independent_audit.py` before reading the two supplied programs. It directly enumerates nondecreasing counter tuples in \(\{0,\ldots,5\}\), filters their outputs, and tests every subset of delivery ranks. It imports neither submitted program.

Every populated cell of the tables at lines 54–60 and 86 matches direct calculation. The blank Case 1 cells at ranks 6 and 7 should be understood as omitted rows, not empty arithmetic allowed sets; those ranks are already excluded by the argument.

The independent results through length 16 are:

| Source and case | Histories with 16 forbidden | Maximum length of any allowed counter prefix | Histories after removing the ban on 16 |
|---|---:|---:|---:|
| \(p_0q\), Case 1, four deliveries | 0 | 4 | 14 |
| \(p_0q\), \(e=11\), five deliveries | 0 | 6 | 12 |
| \(p_0q\), \(e=13\), five deliveries | 0 | 6 | 14 |
| \(2q\), \(e=17\), five deliveries | 1 | 9 | 23 |

The last column counts histories **of length at most 16**. Length-16 histories survive there, so those numbers are not unrestricted totals.

With 16 forbidden, the unique Case 3 history is
\[
c=(0,0,0,1,1,4,4,5,5),
\]
with outputs
\[
(5,6,7,9,10,14,15,17,18).
\]
Its two delivery-rank sets, using one-based ranks, are
\[
(4,6,7,8,9),\qquad(5,6,7,8,9).
\]
Both have their final two deliveries at \(c=5\).

I also ran both submitted programs successfully. `check_note18.py` reproduced `check_note18.txt` exactly. Comparing its enumeration against mine gave exact agreement on counter histories and delivery assignments for all eight variants above.

Thus the requested **14, 12, 14** control counts are confirmed. For example, after allowing 16, Case 1 permits
\[
c=(1,5,5,5),\qquad y=(9,14,15,16),
\]
with all four visits designated as deliveries. The local contradictions used in §2 therefore disappear. This establishes the stated limitation of the argument; it does not disprove “8 or 12.”

No Lean process was run.

**8. Scope and prior work — CORRECT, with search limitations recorded.**

Lines 5–9 and 122–127 state the conclusion without overreach. The proof establishes
\[
\boxed{\text{At least one of 8, 12 and 16 occurs infinitely often in A384336.}}
\]
It identifies no particular member, proves no individual infinitude claim, and does not establish “8 or 12.” The explicit disclaimer of priority is appropriate.

During this review, ending at **2026-12-24 16:03:45 JST**, I inspected the public repository’s README and relevant notes, and searched for:

- `"A384336" "8" "12" "16"`;
- `"A384336" "infinitely" "16"`;
- `A384336` directed at arXiv and `the-omega-institute/trureturing`;
- `oeis-a384336` directed at Left to Solve pull requests.

The retrieved [OEIS entry](https://oeis.org/A384336) states the general infinitude conjecture, and the retrieved [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336) concerns that full conjecture. Neither retrieved text states Theorem G. The searches identified no earlier matching theorem.

Direct retrieval of the referenced trureturing issue/PR and Left to Solve PR failed, so their contents were not independently reviewed here. The search was brief and does not establish novelty or certify that no stronger result exists elsewhere.
