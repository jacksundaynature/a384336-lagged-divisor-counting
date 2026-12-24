> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the first version of the paper proof that at least one of 7 and 12 occurs infinitely often in A384336 (Theorem B of note 16). Line references refer to unpublished first versions; the published text is `notes/16_seven_disjunctions.md`. The two corrections it asks for (the counter list for e = 14, and the time range of the pair bound) are made in note 16 §4. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

**Referee report on Theorem B**

**Verdict: PROVED after the corrections below.** The three-emitter branch and every fourth-emitter branch lead to contradictions. The manuscript contains an incorrect counter entry at line 34 and a horizon issue at line 37. Both are repairable. The eventual “\(e\) delivers last” assertion is compatible with the time used in the final contradiction.

The local-history enumeration was independently reproduced. A short hand proof of its required conclusions is also given below, so the repaired theorem does not depend on that computation.

All manuscript line references refer to the first version of the manuscript.

| Step | Verdict |
|---|---|
| Structural reduction, lines 18–21 | **CORRECT** |
| Three emitters, lines 24–25, for both \(c_0=3,4\) | **CORRECT** |
| Fourth emitter \(e\notin\{13,14\}\), lines 28–30 | **CORRECT**, with the delivery-count argument expanded below |
| Histories for \(e=13,14\), line 34 | **WRONG counter entry for \(e=14\)**; the output histories and properties (i), (ii) are correct |
| Pair bound, line 37 | **GAP in the stated horizon justification**, repaired below; the asymptotic bound follows |
| Clock lower bounds and eventual last delivery, line 38 | **CORRECT**, with uniform quantifiers made explicit below |
| Final contradiction, line 39 | **PROVED** with an explicit source-time convention |

**1. Structural reduction and output formulas — CORRECT.**

Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d).
\]
The recurrence gives
\[
a(t+1)=F_t(a(t))-1.
\]
After the initial counts have frozen, \(C(1)=3\) and \(C(2)=2\). Consequently, at the \(j\)-th visit to the indicated source,
\[
p:\quad j+2,\qquad
2q:\quad 4+C(q)+j,\qquad
pq:\quad 2+C(p)+C(q)+j
\]
for the sufficiently large primes under consideration, with \(p\ne q\). These are exact identities from the divisors of the source; finite-prefix experiments are unnecessary for their proof.

Assume \(F_7\land F_{12}\). The fifth visit to a sufficiently large prime would output \(7\), so every sufficiently large prime has at most four lifetime visits.

Every emitter eventually has stabilized proper-divisor counts and therefore outputs consecutive integers, delivering every sufficiently large integer exactly once. Since \(3,4,5\) are emitters, the full emitter set is either
\[
E=\{3,4,5\}
\quad\text{or}\quad
E=\{3,4,5,e\}.
\]
In the latter case, \(e\ge11\) and none of \(3,4,5\) divides \(e\). Large primes then have exactly four visits, all compulsory emitter deliveries.

Every recurring value has a divisor minimal among its recurring divisors, which is an emitter. Thus every fixed value outside
\[
S_E=\bigcup_{d\in E}d\mathbb N
\]
occurs finitely often.

These arguments require only finitely many forbidden values at a time. Choose a cutoff after their last occurrences and choose the primes sufficiently large that all relevant visits occur beyond that cutoff. No assertion that the entire tail lies in \(S_E\) is needed.

**2. Three emitters — CORRECT for both \(c_0=3\) and \(c_0=4\).**

Fix a sufficiently large prime \(p_0\), whose lifetime multiplicity is \(c_0\in\{3,4\}\). Choose \(q\) sufficiently large that every visit to \(p_0q\) follows the last visit to \(p_0\). At successive visits to \(p_0q\), write
\[
y_j=2+c_0+c_j+j,\qquad
0\le c_j\le4,\qquad c_{j+1}\ge c_j.
\]

At the third compulsory product delivery, \(j\ge3\) and \(c_j\ge3\), so
\[
y_j\ge8+c_0\ge11.
\]
Values \(11,12,13,14\) are forbidden, hence this output is at least \(15\). Meanwhile \(y_1\le11\), and \(11\) is forbidden, so \(y_1\le10\).

Therefore some consecutive outputs cross from at most \(10\) to at least \(15\). Since
\[
y_{j+1}-y_j=1+c_{j+1}-c_j\le5,
\]
this crossing must be
\[
y_j=10,\qquad c_j=0,\qquad c_{j+1}=4.
\]
Thus \(j=8-c_0\), and all earlier \(c_i\) are zero. In particular,
\[
y_{5-c_0}=7.
\]
For \(c_0=3\), this is \(y_2\); for \(c_0=4\), it is \(y_1\). Both are contradictions.

**3. Fourth emitter other than \(13,14\) — CORRECT.**

For \(2q\),
\[
y_j=4+c_j+j,\qquad 0\le c_j\le4.
\]
At the fourth compulsory delivery, \(c_j=4\) and \(j\ge4\), so \(y_j\ge12\).

If \(e\ge15\), values \(11,12,13,14\) are forbidden. Since \(y_1\le9\), reaching the fourth delivery requires a crossing from at most \(10\) to at least \(15\). As above, this forces \(y_j=10\), \(c_j=0\), now with \(j=6\). It follows that \(y_3=7\), a contradiction.

If \(e=11\), values \(12,13,14,17\) are forbidden. A crossing from at most \(10\) gives the preceding contradiction. The remaining possibility crosses from \(11\) to at least \(15\).

For the output immediately before that crossing,
\[
j+c_j=7.
\]
The required jump implies \(c_j\le1\). The case \(c_j=0\) again produces an earlier \(7\). Hence \(j=6\), \(c_6=1\). Avoiding \(7\) at rank \(3\) forces \(c_3=1\), so ranks \(3,4,5,6\) output
\[
8,9,10,11.
\]
The crossing then forces \(c_7=4\).

Before rank \(7\), there can be at most one compulsory product delivery, because \(C(q)\le1\). The other three compulsory deliveries therefore require at least ranks \(7,8,9\). Rank \(9\) outputs
\[
4+4+9=17,
\]
a contradiction.

**4. The \(e=13,14\) histories — corrected and PROVED.**

Line 34 states that the prime-count history is
\[
(0,0,1,1,1,3,4,4)
\]
in both cases. This is **WRONG for \(e=14\)**: at rank \(6\), count \(3\) outputs \(4+3+6=13\), not \(14\).

The correct tables are:

| \(e\) | Counts \(C(q)\) at successive visits to \(2q\) | Outputs |
|---:|---|---|
| \(13\) | \((0,0,1,1,1,3,4,4)\) | \((5,6,8,9,10,13,15,16)\) |
| \(14\) | \((0,0,1,1,1,4,4,4)\) | \((5,6,8,9,10,14,15,16)\) |

Here is a hand proof of exhaustiveness.

After the initial counts freeze, the counter of \(2q\) starts at \(5\). Its subsequent events are visits to \(q\) or \(2q\). A visit to \(2q\) outputs the counter’s pre-event value; a visit to \(q\) consumes that counter level without making it a \(2q\)-output. There are exactly four \(q\)-events.

For \(e=13\), the five levels
\[
7,11,12,14,17
\]
are forbidden outputs. For \(e=14\), they are
\[
7,11,12,13,17.
\]
Crossing all five would require five \(q\)-events. Hence every \(2q\)-output is below \(17\).

Stop at the fourth compulsory delivery of \(2q\). Here \(C(q)=4\), so its output is at least \(12\).

- For \(e=13\), the possible outputs are \(13,15,16\). If it were \(13\), the forbidden levels \(7,11,12\) consume three \(q\)-events. At most two \(q\)-events precede level \(11\), allowing at most two compulsory deliveries there; only one product event, at level \(13\), follows. Thus four deliveries are impossible. If the output were \(15\), the four \(q\)-events are forced at \(7,11,12,14\). There can be at most one compulsory delivery before level \(11\), one at level \(13\), and one at level \(15\): again at most three.
- For \(e=14\), the possible outputs are \(14,15,16\). All four \(q\)-events are forced at \(7,11,12,13\). There can be at most one compulsory delivery before level \(11\), followed by at most two through level \(15\).

Therefore the fourth compulsory delivery outputs \(16\). The four forbidden levels below \(16\) consume all four \(q\)-events, forcing precisely the displayed histories. A further product visit would output forbidden \(17\).

In both cases, the compulsory delivery ranks are
\[
(r,6,7,8),\qquad r\in\{3,4,5\}.
\]
Thus properties (i) and (ii) at lines 35–36 are **CORRECT**: the first product visit outputs \(5\) before \(q\) appears, and ranks \(7,8\) are compulsory deliveries after the fourth visit to \(q\).

**5. Pair bound — PROVED after repairing the horizon.**

The sentence at line 37, translated as

> “Primes \(p<q\le L_N\) have completed their four deliveries by position \(N-1\),”

does not follow with the frontiers defined at line 8. An output frontier at source horizon \(N\) can include a value arriving at position \(N+1\).

Use instead
\[
\ell_N=\min_{d\in E}C_N(d).
\]
For every sufficiently large \(x\le\ell_N\), each emitter has delivered \(x\) by \(N-1\). This is K1 for the core streams; the same proof applies to \(e\), whose eventual output shift is at least \(2\).

For distinct sufficiently large primes \(p,q\le\ell_N\), both prime lifetimes are therefore complete by \(N-1\). If the first visit to \(pq\) followed both completions, its output would be
\[
3+4+4=11,
\]
which is forbidden for \(e=13,14\). Hence that first visit precedes their joint completion, and its successor is counted by horizon \(N\).

Its output belongs to
\[
\{3,4,5,6,8,9,10\}.
\]
Distinct prime pairs give distinct product sources and successor positions. Consequently,
\[
\binom{\pi(\ell_N)-K}{2}
\le
U+V+Z+Y+C_N(8)+C_N(9)+C_N(10)
\tag{1}
\]
for a fixed \(K\), at every sufficiently large horizon.

The unconditional clocks from note 14 §2 give
\[
\pi(V),\pi(Z)\le U+3,
\qquad V,Z=O(U\log U).
\]
Prime inversion from note 13 §3.2 gives
\[
C_N(x)\ll
\bigl(P_N(x)+U+1\bigr)\log\bigl(P_N(x)+U+2\bigr).
\]
Using
\[
P_N(6)=5+U,\quad P_N(9)=3+U,\quad
P_N(8)=5+V,\quad P_N(10)=5+Z,
\]
the right side of (1) is \(O(U\log^2U)\). Therefore
\[
\pi(\ell_N)=O(\sqrt U\log U),\qquad
\ell_N=O(\sqrt U\log^2U).
\]
Since the emitter shifts are fixed,
\[
L_N=\ell_N+O(1),
\]
proving the claimed bound for \(L_N\).

The cited paper lemmas suffice; no conditional maximum estimate or slow-emitter-removal theorem is needed.

**6. Clock lower bounds and “\(e\) is last” — PROVED uniformly.**

For every sufficiently large prime \(q\le U_N\), the first visit to \(2q\) outputs \(5\) before the first visit to \(q\). That prime has been delivered by \(3\) by \(N-1\), so this \(5\) is counted by \(N\). Distinct \(q\) give distinct positions. Hence
\[
Z_N\ge\pi(U_N)-O(1)\gg\frac{U_N}{\log U_N}.
\]
Together with `Six.clock_UZ`,
\[
V_N+3\ge\pi(\min(U_N,Z_N))
\gg\frac{U_N}{\log^2U_N}.
\]
Thus
\[
\min(f_3(N),f_4(N),f_5(N))
\gg\frac{U_N}{\log^2U_N}.
\tag{2}
\]
Comparing (2) with the pair bound shows, at **every sufficiently large horizon**,
\[
f_e(N)=L_N,\qquad
\frac{\min(f_3(N),f_4(N),f_5(N))}{f_e(N)}
\longrightarrow\infty.
\tag{3}
\]

In particular, consider a sufficiently late source position \(t\) with
\[
a(t)=e,\qquad a(t+1)=q
\]
for a large prime \(q\). Then \(f_e(t)=q\). By (3), every core frontier already exceeds \(q\), so all three core deliveries of \(q\) have already arrived. Thus \(e\)'s delivery at \(t+1\) is the fourth and last visit to \(q\).

This establishes the required last-delivery assertion at precisely the times needed next.

**7. Final contradiction and time compatibility — PROVED.**

Choose the source position \(t\) above beyond the common threshold for all estimates.

Ranks \(7,8\) of \(2q\) are compulsory deliveries after the final visit to \(q\). At least one comes from a core emitter \(M\in\{3,4,5\}\), since \(e\) delivers \(2q\) only once. At source horizon \(t\), this emitter has not yet delivered \(2q\). Therefore
\[
\min(f_3(t),f_4(t),f_5(t))
\le f_M(t)<2q=2f_e(t)=2L_t.
\]
The upper and lower estimates imply
\[
c\,\frac{U_t}{\log^2U_t}
<
2C\sqrt{U_t}\log^2U_t,
\]
which fails as \(U_t\to\infty\).

There is no incompatible time range: the estimates hold at every sufficiently large horizon, while the source times when \(e\) delivers unbounded primes tend to infinity. Both \(e=13\) and \(e=14\) are eliminated.

Therefore
\[
\boxed{\text{At least one of \(7\) and \(12\) occurs infinitely often in A384336.}}
\]

**8. Independent computations — NUMERICAL.**

The independent program `independent_histories.py` examined **56,656 candidate profiles across 23 parameter rows**: the 21 admissible fourth emitters \(11\le e\le60\), and the three-emitter \(p_0q\) cases \(c_0=3,4\). Exactly the two corrected histories above survived. For each of \(e=13,14\), all lengths through \(12\) were examined; the fifth-forbidden-level argument proves this bound sufficient.

The separate program `verify_recurrence.py` generated positions \(1\) through \(1,000,001\), checking source positions through \(1,000,000\). It passed:

- 999 comparisons with direct counting of earlier positions;
- 140,919 large-prime successor checks;
- 75,070 checks of the \(2q\) formula;
- 101,446 checks of the distinct-prime \(pq\) formula.

Outputs are in `independent_histories.json` and `recurrence_checks.json`. These finite checks support the audit; the proof above supplies the infinitary argument. No Lean compilation was performed.

**9. Published repository — neither Theorem A nor Theorem B was found.**

The live default branch was checked and matched the clean local checkout at commit `fc5eb7948667e90243c4ff61e2956bda9e77d55a`. Searches across the repository’s notes, reviews, and Lean sources found neither requested disjunction. Its published [status note](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/fc5eb7948667e90243c4ff61e2956bda9e77d55a/notes/15_seven_status.md) records the earlier unresolved work on \(7\). The [README](https://github.com/jacksundaynature/a384336-lagged-divisor-counting/blob/fc5eb7948667e90243c4ff61e2956bda9e77d55a/README.md) lists \(5\) or \(12\), and \(5\) or \(16\), as earlier disjunctions; these do not establish Theorem A or B.

Additional indexed searches queried `A384336` on OEIS, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull-request pages. The [OEIS entry](https://oeis.org/A384336) states the full recurrence conjecture. These limited searches do not establish global priority.

Searches and verification were performed on 2026-12-24.
