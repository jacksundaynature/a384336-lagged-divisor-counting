> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns Lemma V½, Table 2, Theorem H⁺⁺ and Corollary 2(b) of note 20 (called Corollary 2′ in the report). **M** and **P** are two earlier texts in Japanese, which are not published; the line and section numbers with M and P are to those texts. The published text is `notes/20_eight_eleven_thirteen.md`. The corrections are made there: the limit of the method in the Remarks of §4, and the observation about multiples and the count after it in §9.2. The grid search mentioned in the report is not used in the note. The method of note 20 comes from a pull request (lefttosolve2/open-math-agents#281431) that names the same family of models for its own proof, so the referee may not be independent of the source of the method. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

**Referee report**

The principal results in §§1–3 are **PROVED**. Table 2 is correct, and the nine-interval argument works. Two qualifications are needed: the method-limit discussion contains an overbroad intermediate assertion, and §4’s observation is false as stated because it includes the exceptional initialization at position 1. The intended emitter version and the subsequent counting conclusion admit short repairs.

References **M:L** mean line L of the supplied `02_slow_four.md`; **P:L** refers to the preceding `01_four_visits.md`. **N19** denotes published note 19.

| Requested item | Verdict |
|---|---|
| 1. Lemma V½, including the inversion giving \(Z\le V^{1+o(1)}\) | **PROVED** |
| 2. Proposition C(\(\alpha\)), Table 2, and \(4\cdot2<9\) | **PROVED** |
| 2. Threshold \(\alpha>2^{-1/9}\) | **PROVED**, with the scope correction below |
| 3. Theorem H⁺⁺ and Corollary 2′ | **PROVED**; their stated dependency distinction is correct |
| 4. Observation for every \(d\ge1\) | **WRONG as stated**; the emitter version is **PROVED** |
| 4. “First visit” and “second visit” assertions | **GAP**, repairable without weakening the counting conclusion |

**1. Lemma V½ — PROVED**

**The use of Lemma 1 is correct, M:18–19.** Take
\[
r=1,\qquad v=5,\qquad y=\min(Z_N,U_N).
\]
Its hypotheses are exactly \(y\le C_N(5)\) and \(y\le C_N(3)\). Since \(P_N(5)=3\) for large \(N\),
\[
\pi(\min(Z,U))\le V+7.
\]
Neither \(H\), finiteness of 7, nor N19’s main theorem is involved.

If \(Z\ge U\), this gives
\[
V\ge U^{1-o(1)}.
\]
On horizons with \(Z<U\), it instead gives
\[
\pi(Z)\le V+7,
\qquad Z\le V^{1+o(1)}.
\]
This inversion is valid along that subsequence: both \(V\) and \(Z\) tend to infinity unconditionally. Alternation between the two cases causes no problem.

**The second-visit bound is correct, M:21.** Every prime \(q\ge3\) with \(C_N(q)\ge2\) has a second visit, at a position at most \(N\), outputting 4. Distinct primes give distinct source positions. Hence
\[
\#\{q\ge3:C_N(q)\ge2\}\le V+1.
\]

**The prime-pool estimates are correct, M:23–26.** Fix \(0<\eta<1/2\), and suppose, along arbitrarily large horizons, that
\[
V\le U^{1/2-\eta}.
\]
The case \(Z\ge U\) is already excluded for sufficiently large such horizons. Thus \(Z<U\) and \(Z\le V^{1+o(1)}\).

Put
\[
P_0=V^{1+\eta/2},\qquad P=V^{1+\eta},
\]
and take primes in
\[
R=(P_0,P],\qquad Q=(P,U/P].
\]
Because
\[
P\le U^{(1/2-\eta)(1+\eta)}
\le U^{1/2-\eta/2},
\]
the upper endpoint \(U/P\) exceeds \(P\) by a fixed power of \(U\). Prime-counting estimates therefore give
\[
|R|\ge P^{1-o(1)},\qquad
|Q|\ge(U/P)^{1-o(1)}.
\]
Both cardinalities dominate \(V\). Removing primes with at least two visits leaves
\[
|R'|\ge P^{1-o(1)},\qquad |Q'|\ge |Q|/2.
\]

**The first-product-visit argument is correct, M:28–32.** For \(p\in R'\), \(q\in Q'\), one has \(p<q\) and \(pq\le U\). Source 3 has delivered \(p,q,pq\), in that order, by \(N\).

At the first visit \(s\) of \(pq\),
\[
a(s+1)=3+C_{s-1}(p)+C_{s-1}(q)\in\{3,4,5\}.
\]

Outputs 4 or 5 account for at most \(V+Z+2\) products, with the permitted successor-position shift.

For output 3, both prime counts are zero at \(s-1\). Let \(r\) be the position of the delivery of \(p\) by 3. Then \(s<r\), so the occurrence of 3 at \(s+1\) is no later than the occurrence of 3 at \(r-1\). The latter is the \((p-2)\)-nd visit of 3. Since \(p\le P\), all these output-3 positions belong to at most the first \(\lfloor P\rfloor\) occurrences of 3. Distinct products give distinct positions.

Unique factorization consequently yields
\[
|R'||Q'|\le V+Z+P+2.
\]
The left side is at least \(U^{1-o(1)}\), whereas the right side is
\[
V^{1+\eta+o(1)}
\le U^{1/2-\eta/2+o(1)}.
\]
This is impossible for sufficiently large horizons.

Thus, for every \(\eta>0\), eventually
\[
V_N>U_N^{1/2-\eta},
\]
which proves Lemma V½. The unconditional status asserted at M:12–14 is correct.

**2. Proposition C(\(\alpha\)) — PROVED**

It suffices to exclude eventual simultaneous lower bounds with
\[
\alpha_0=0.9399.
\]
Any exponent \(\alpha\ge\alpha_0\) implies these lower bounds once \(U>1\).

**The quantitative modification is valid, M:49–53.** At a clock \(n\) with
\[
U_n=\lceil T^x\rceil,
\]
the assumed eventual bounds imply
\[
V_n,Z_n\ge T^{\alpha_0x}.
\]
In particular, the weaker bounds \(T^{(\alpha_0-\varepsilon)x}\) used in the manuscript hold.

The upper bound
\[
|A(n)|\le T^{x+5\varepsilon}
\]
also remains valid. All ten clock exponents are less than 4. Lemma 2′ gives, for sufficiently large \(T\),
\[
C_n(v)\le U_n^{1+\varepsilon}
\le T^{x+4\varepsilon}\qquad(3\le v\le13),
\]
and the finite sum is absorbed by another \(T^\varepsilon\).

Thus the earlier argument extends to these clocks; its original restriction to clocks at most 2.7 is not an obstruction.

**Table 2 is correct, M:55–74.** Independent exact rational arithmetic gives:

| \(k\) | Pair | \(s_k\) | \(s_k-x_k\) | \(\alpha_0x_{k+1}-s_k\) |
|---|---|---:|---:|---:|
| 1 | \((1,1)\) | 2.00 | 0.005 | 0.0245446 |
| 2 | \((1,2)\) | 2.18 | 0.026 | 0.0193660 |
| 3 | \((2,2)\) | 2.36 | 0.020 | 0.0555430 |
| 4 | \((1,3)\) | 2.63 | 0.060 | 0.0054796 |
| 5 | \((2,3)\) | 2.81 | 0.006 | 0.0284980 |
| 6 | \((2,4)\) | 3.05 | 0.030 | 0.0074947 |
| 7 | \((3,3)\) | 3.26 | 0.007 | 0.0146116 |
| 8 | \((3,4)\) | 3.50 | 0.016 | 0.0077068 |
| 9 | \((4,4)\) | 3.74 | 0.008 | 0.0092611 |

The omitted pair is indeed \((1,4)\), whose sum is \(2.87\). Also,
\[
\alpha_0x_1-b_4
=0.9399(1.995)-1.87
=0.0051005.
\]
Every stated margin is therefore at least \(0.005\).

For example, \(\varepsilon=10^{-4}\) satisfies simultaneously
\[
b_4<(\alpha_0-\varepsilon)x_1,\qquad
s_k<(\alpha_0-\varepsilon)x_{k+1},\qquad
s_k-x_k>7\varepsilon.
\]
This explicitly supplies a common error parameter for all ten clocks.

**The assignment and intersection argument is correct, M:72–74.** Let \(P_i\) be the four disjoint prime pools, with
\[
|P_i|\ge T^{b_i-\varepsilon}.
\]
For an interval \(I_k\), let \(N_i^{(k)}\) contain the primes of pool \(i\) missing that interval.

The modified Lemma 7′ applies because all pool primes already have three deliveries at the first clock, and the relevant products have three deliveries by the next clock. If both primes miss the interval, their product must already belong to \(A(n_k)\).

For a nondiagonal pair,
\[
|N_i^{(k)}||N_j^{(k)}|\le T^{x_k+5\varepsilon},
\]
and hence
\[
\frac{|N_i^{(k)}|}{|P_i|}
\frac{|N_j^{(k)}|}{|P_j|}
\le T^{x_k-s_k+7\varepsilon}
\le T^{-0.0043}.
\]
One missing fraction is therefore less than \(1/3\) for large \(T\).

For a diagonal pair,
\[
\binom{|N_i^{(k)}|}{2}\le T^{x_k+5\varepsilon},
\]
which similarly makes its missing fraction less than \(1/3\).

Assign each interval to an eligible pool having missing fraction less than \(1/3\). Nine assignments to four pools force some pool to receive at least three assignments:
\[
9>4\cdot2.
\]
The union of the three corresponding missing sets has cardinality less than the pool size. Thus one prime visits all three disjoint intervals. It already had three visits at the first clock, so it has at least six visits, contradicting the five-visit cap under \(H\).

This is a complete hand proof. The independent enumeration of all 32 assignments is supplementary: 24 have maximum load 3, and 8 have maximum load 4.

**The method threshold is PROVED, with a scope correction at M:76–78.**

For the displayed family, where \((1,1)\) is retained, the manuscript’s argument is correct:
\[
s_{\min}=2b_1,\qquad
b_4<\alpha x_1<2\alpha b_1.
\]
Nine selected sums require eight successive ratios exceeding \(1/\alpha\). Therefore
\[
\alpha^{-8}
<\frac{s_{\max}}{s_{\min}}
\le\frac{b_4}{b_1}
<2\alpha,
\]
and
\[
\alpha>2^{-1/9}.
\]

However, the assertion at M:76 that \(b_4/b_1<2\alpha\) is necessary for *every* nine-interval configuration is **WRONG** if dropping \((1,1)\) is allowed. For example, take
\[
\alpha=0.99,\qquad b=(1,1.5,1.8,2.2),
\]
and omit \((1,1)\). The selected sums are
\[
2.5,\ 2.8,\ 3,\ 3.2,\ 3.3,\ 3.6,\ 3.7,\ 4,\ 4.4.
\]
They satisfy
\[
b_4<\alpha s_{\min},\qquad s_k<\alpha s_{k+1},
\]
so clocks satisfying the configuration inequalities exist. Nevertheless,
\[
b_4/b_1=2.2>1.98=2\alpha.
\]

The claimed threshold survives without this intermediate assertion. For any such configuration,
\[
b_4<\alpha x_1<\alpha s_{\min},
\qquad s_{\max}\le2b_4.
\]
Consequently,
\[
\alpha^{-8}
<\frac{s_{\max}}{s_{\min}}
\le\frac{2b_4}{s_{\min}}
<2\alpha.
\]
This proves the same necessary condition \(\alpha^9>1/2\).

More generally, if this counting method uses \(m\) pools and \(K\ge2m+1\) intervals, then
\[
\alpha^{K}>1/2,
\]
and hence, for \(0<\alpha<1\),
\[
\alpha^{2m+1}>1/2.
\]
For \(m>4\), this necessary threshold is larger. These are obstructions to the specified configuration method, not assertions that configurations exist arbitrarily close to the thresholds.

**The supplementary grid optimum at M:78–79 is not independently certified here.** Moreover, `alpha2.py`:5–7 searches restricted ranges:
\[
1.10\le b_2\le1.39,\qquad
b_2<b_3\le1.89,\qquad
b_3<b_4\le1.99,
\]
with \(b_1=1\). Without a completeness reduction, its output should be described as the best value in that searched region, rather than over the entire \(0.01\)-grid.

**3. Theorem H⁺⁺ and Corollary 2′ — PROVED**

**Theorem H⁺⁺, M:85–88.** Suppose contrary to its conclusion that
\[
V_N\ge U_N^{0.94}
\]
for every sufficiently large \(N\).

Corollary 1 of the preceding manuscript supplies a fixed prime \(p_0\ge7\) having exactly five lifetime visits. Lemma B′ then gives
\[
Z_N\ge\min(U_N,V_N)^{1-o(1)}
\ge U_N^{0.94-o(1)}.
\]
Thus eventually
\[
V_N,Z_N\ge U_N^{0.9399},
\]
contradicting Proposition C(\(\alpha_0\)).

Negating the eventual lower bound gives exactly
\[
V_N<U_N^{0.94}
\quad\text{for infinitely many }N.
\]

Its dependency chain is:
\[
\text{N19’s main theorem}
\longrightarrow\text{Corollary 1}
\longrightarrow\text{existence of }p_0,
\]
followed by Lemma B′ and Proposition C(\(\alpha_0\)). Corollary 1 also uses Theorem H. Thus Theorem H⁺⁺ **does depend on N19’s main theorem**.

For completeness, Lemma B′ uses only a fixed five-visit prime, the delivery/counting facts, and avoidance of outputs 8 and 11. At the first two visits of \(p_0q\), avoidance of 8 forces a prior visit of \(q\), and avoidance of 11 forces output 10 at the second product visit. Counting these sources and applying inversion with \(v=10,r=2\) gives
\[
Z\ge\min(U,V)^{1-o(1)}.
\]
It does not require Lemma A.

**Corollary 2′, M:90–93.** Suppose instead that eventually
\[
C_N(7)\ge U_N^{0.94}.
\]
Lemma 1 with \(r=1,v=7\) gives
\[
\pi(\min(C_N(7),U_N))\le V_N+7,
\]
and hence
\[
V_N\ge U_N^{0.94-o(1)}.
\]
Its application with \(r=2,v=7\) gives
\[
\pi(\min(C_N(7),U_N,V_N))\le Z_N+7,
\]
so
\[
Z_N\ge U_N^{0.94-o(1)}.
\]
Again Proposition C(\(\alpha_0\)) supplies a contradiction.

This proof uses **neither Corollary 1 nor Lemma B′ nor N19’s main theorem**. It requires only the unconditional setup, inversion, and Proposition C(\(\alpha_0\)). The dependency statement at M:90 is correct.

| Result | Uses Corollary 1? | Uses Lemma B′? | Uses N19’s main theorem? |
|---|---|---|---|
| Lemma V½ | No | No | No |
| Proposition C(\(\alpha_0\)) | No | No | No |
| Theorem H⁺⁺, as proved | Yes | Yes | Yes |
| Corollary 2′ | No | No | No |

**4. Multiples-of-\(d\) observation — WRONG as stated; intended version repairable**

**The universal formulation at M:106 is WRONG.** It includes the exceptional initial visit of 1, whose output is prescribed by initialization rather than the recurrence formula.

The actual sequence begins
\[
a(1)=1,\qquad a(2)=2,\qquad a(3)=1.
\]
Take
\[
d=1,\quad x=2,\quad s=1,\quad t=2.
\]
Here \(d\mid x\), and the earlier visit of \(d\) outputs
\[
a(s+1)=2.
\]
The visit of \(x\) outputs
\[
a(t+1)=1,
\]
which is smaller, contrary to M:106.

The invalid step at M:108–109 is applying
\[
a(s+1)=F_{s-1}(d)
\]
to \(s=1\).

**The observation is PROVED after restricting to \(d\ge2\).** This includes every emitter used in §4. If \(d\mid x\), \(a(s)=d\), \(a(t)=x\), and \(2\le s<t\), then
\[
a(t+1)=F_{t-1}(x)\ge F_{t-1}(d)
\ge F_{s-1}(d)+1=a(s+1)+1.
\]
The second inequality follows because the visit at \(s\) contributes an additional occurrence of the divisor \(d\).

Thus the proof is correct for \(d=3,4,5,7\).

**The “first visit” conclusion at M:111–112 has a GAP.** Interpreting an “extra visit” as a visit outside the four deliveries by \(3,4,5,7\), suppose its source is a multiple of 3. The corrected observation proves that this extra visit precedes the delivery by 3: a multiple of 3 cannot output \(q\) after 3 has already output \(q\).

It does **not** establish that the extra visit precedes deliveries by 4, 5, and 7. Therefore the claims that it is the first visit of \(q\), and that the delivery by 3 is the second visit, are unsupported. Those order claims should be removed. Also, “extra” should not be identified with “chronologically fifth.”

**The bound at M:113 is nevertheless PROVED with a weaker statement.** If \(q\le U_N\), source 3 has delivered \(q\) by \(N\). Any extra visit preceding that delivery therefore implies
\[
C_N(q)\ge2.
\]
Consequently there are at most \(V_N+1\) such primes. It is unnecessary to identify which visit outputs 4: the second visit does so, regardless of the delivery’s rank.

The corresponding precedence assertions for multiples of \(4,5,7\) are also correct: an extra visit from a multiple of \(d\) must precede \(d\)’s delivery.

The qualitative conclusion at M:114 remains valid at horizons where \(V_N=o(\pi(U_N))\), including horizons with \(V_N<U_N^{1-\varepsilon}\) for fixed \(\varepsilon>0\). In fact, a stronger elementary statement holds: among sufficiently large primes \(q\le U_N\), at most \(V_N+1\) have **any extra visit already completed by \(N\)**. Such a prime has both its extra occurrence and its distinct delivery by 3, so its count is at least two.

A sufficient replacement for M:111–114 is:

> If an extra visit of a sufficiently large prime \(q\) comes from a multiple of \(d\in\{3,4,5,7\}\), it precedes \(d\)’s delivery of \(q\). For \(d=3\) and \(q\le U_N\), both occurrences have happened by \(N\), so \(C_N(q)\ge2\). There are at most \(V_N+1\) such primes.

These corrections do not affect §§1–3.

**Verification evidence and limitations**

**PROVED:** The arguments above establish Lemma V½, Proposition C(\(0.9399\)), the method threshold with its corrected justification, Theorem H⁺⁺, Corollary 2′, and the repaired emitter observation.

**NUMERICAL:** The independent `independent_check.py` completed with exit status 0. It checked all nine table rows using rational arithmetic, the common choice \(\varepsilon=10^{-4}\), all 32 assignments, and the configuration counterexample to the overbroad intermediate inequality. A direct implementation of the sequence definition reproduced the stated initial terms and the eight counts at \(N=10^4\). It also confirmed the initialization counterexample to §4. The supplied `alpha3.py` completed successfully and reproduced Table 2. I did not reproduce §5’s computation through \(10^6\).

The optional run of `alpha2.py` was not completed. Its claimed optimum \(0.93594\) is therefore not reported as reproduced.

The work was single-threaded; no Lean process or subagent was used. No external priority search was performed, and I make no novelty claim. Local verification was completed by **2026-12-24 17:35:12 JST**, against published repository commit `95f283d1b39aa0367819cc36b116945b28d409ed`.
