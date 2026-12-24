> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the English text of note 20. **M** is the version of `notes/20_eight_eleven_thirteen.md` that the referee read, and **S** is the version of `programs/check_note20.py` that the referee read, then named `note20_tables.py`; the line numbers with M and S are to those versions. After the report the description of the list in §9.3 was corrected (item 7), the status texts were updated, and a count of the longer histories was added to the program; the proofs are unchanged. **J1**, **J2**, **J4** and **J5** are earlier texts in Japanese, which are not published. The method of note 20 comes from a pull request (lefttosolve2/open-math-agents#281431) that names the same family of models for its own proof, so the referee may not be independent of the source of the method. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The program `independent_check.py` named in the report is not included.

**Confirmation review of English note 20**

The main proofs, the general Proposition C, and the corrections requested in ANS-554 and ANS-556 are **CORRECT**. Proposition E5 and Lemma S are also **CORRECT**.

One correction is needed in §9.3: the program enumerates **minimal successful prefixes**, whereas the English text claims to enumerate all histories through the fifth delivery. The Japanese source explicitly included the minimality qualification. Restoring it repairs the discrepancy without affecting any main theorem.

References below use:

- **M**: `20_eight_eleven_thirteen.md`.
- **S**: `note20_tables.py`.
- **J1**: `01_four_visits.md`.
- **J2**: `02_slow_four.md`.
- **J4**: `04_extra_visits.md`.
- **J5**: `05_slow_emitter.md`.

All references are to the line numbers of the supplied files.

| Requested item | Verdict |
|---|---|
| §4: general Proposition C, including \(\varepsilon=\delta/20\) | **CORRECT** |
| Tables 1 and 2 | **CORRECT** |
| Threshold argument using the least selected sum \(s_1\) | **CORRECT** |
| Corrections from ANS-554 and ANS-556 | **CORRECT** |
| §9’s unused/unreviewed/computational labels | **CORRECT** as historical labels of the version read |
| §9.2: E4 constraints | **CORRECT** |
| §9.3: Proposition E5 and Lemma S | **CORRECT** |
| §9.3: enumeration of “all sequences … up to the fifth delivery” | **WRONG as written**; correct for minimal successful prefixes |
| English fidelity and main status table | **CORRECT**, except for that omitted qualification |
| Numerical counts in §9.4 | Independently reproduced through \(10^4\); verification through \(10^6\) remains **GAP**, as explained below |

**1. General Proposition C — CORRECT**

The conditions at M:147–152 are sufficient under the standing assumption \(0<\alpha\le1\).

First, the clock estimates at M:121–131 work for arbitrary finitely many fixed positive clock exponents. Given the desired additive exponent error \(\varepsilon\), choose the underlying error in \(F_\alpha\) and Lemma 2′ sufficiently small relative to the largest clock exponent. Since
\[
U_n=\lceil T^x\rceil=T^{x+o(1)},
\]
this gives, simultaneously at all clocks,
\[
U_n,V_n,Z_n\ge T^{\alpha x-\varepsilon},
\qquad
C_n(v)\le T^{x+\varepsilon}\quad(3\le v\le13).
\]
The finite sum in the bound for \(A(n)\) is then absorbed into a further factor \(T^\varepsilon\), giving (3). Thus the English generalization avoids the earlier restriction to a particular bounded range of clocks.

At M:156, every quantity defining \(\delta\) is strictly positive. With
\[
\varepsilon=\delta/20,
\]
the proof proceeds correctly:

- **Step 1, M:161.** Both primes lie below \(T^{b_m}\), and
  \[
  b_m<\alpha x_1\le\alpha x_k,\qquad
  pq\le T^{s_k},\qquad s_k<\alpha x_{k+1}.
  \]
  Lemma 7′ therefore forces their product into \(A(n_k)\) if both primes miss the interval.

- **Step 2, off-diagonal case, M:164–165.** Unique factorization and disjoint prime pools give
  \[
  |\mathcal N_i(k)|\,|\mathcal N_j(k)|
  \le T^{x_k+2\varepsilon}.
  \]
  Dividing by the pool sizes gives a product of missing proportions at most
  \[
  T^{x_k-s_k+4\varepsilon}
  \le T^{-\delta+4\varepsilon}
  =T^{-4\delta/5}.
  \]
  One missing proportion is consequently at most \(T^{-2\delta/5}<1/3\).

- **Step 2, diagonal case, M:166.** Counting distinct unordered pairs gives
  \[
  \binom{|\mathcal N_i(k)|}{2}\le T^{x_k+2\varepsilon}.
  \]
  Hence, for large \(T\),
  \[
  \frac{|\mathcal N_i(k)|}{|\mathcal P_i|}
  \le3T^{(x_k-s_k)/2+2\varepsilon}
  \le3T^{-2\delta/5}<1/3.
  \]

- **Step 3, M:168.** Since \(R>2m\), some size receives at least three charges. The union of the three corresponding missing sets has fewer elements than its prime pool. A prime outside that union visits all three intervals.

- **Step 4, M:170.** That prime already has three deliveries by \(n_1\), by (L1). Three later visits in disjoint intervals give at least six lifetime visits, contradicting (0.8′).

The charging may depend on \(T\). This causes no problem: for each sufficiently large \(T\), all inequalities hold simultaneously and the pigeonhole argument applies to that \(T\).

This is a complete hand proof.

**2. Tables and threshold — CORRECT**

**Tables 1 and 2, M:172–205.** Independent exact rational arithmetic confirms every sum, margin, endpoint, and charge option.

| Quantity | Table 1 | Table 2 |
|---|---:|---:|
| \(\alpha\) | \(1\) | \(0.9399\) |
| \(\alpha x_1-b_m\) | \(0.169\) | \(0.0051005\) |
| Minimum margin \(\delta\) | \(0.005\) | \(0.005\) |
| Number of allowed charge assignments | \(64\) | \(32\) |

Thus \(\varepsilon=\delta/20=0.00025\) works in the English proof for both tables. Every displayed Table 2 delivery margin is correctly rounded down.

The independent assignment counts are:

- Table 1: maximum load 3 in 32 assignments and maximum load 4 in 32.
- Table 2: maximum load 3 in 24 assignments and maximum load 4 in 8.

These computations supplement the hand pigeonhole proof.

**Threshold, M:208–210.** The corrected argument is valid for arbitrary selected pairs. From (L2),
\[
s_{k+1}>x_{k+1}>s_k/\alpha,
\]
so
\[
\frac{s_R}{s_1}>\alpha^{-(R-1)}.
\]
Meanwhile,
\[
b_m<\alpha x_1<\alpha s_1,\qquad s_R\le2b_m,
\]
and therefore
\[
\alpha^{-(R-1)}<2\alpha,
\qquad\alpha^R>1/2.
\]

Because the sums strictly increase, no pair is repeated. Thus
\[
R\le\frac{m(m+1)}2,\qquad R>2m
\]
forces \(m\ge4\) and \(R\ge9\). For \(0<\alpha\le1\),
\[
\alpha>2^{-1/R}\ge2^{-1/9}.
\]

This proves the stated necessary threshold. It does not establish existence of layouts above it.

The example
\[
\alpha=0.99,\qquad b=(1,1.5,1.8,2.2)
\]
also checks correctly. Omitting \((1,1)\), the selected sums are
\[
2.5,\ 2.8,\ 3,\ 3.2,\ 3.3,\ 3.6,\ 3.7,\ 4,\ 4.4.
\]
They admit clocks satisfying (L1)–(L3), despite
\[
b_4=2.2>1.98=2\alpha b_1.
\]
The supplied script’s exact construction reproduces this example. The replacement of \(2b_1\) by the least **selected** sum \(s_1\) is precisely the required repair.

**3. Corrections from ANS-554 and ANS-556 — CORRECT**

**Direct versus indirect dependence, M:276–282.** The corrected wording is accurate:

- Theorem H, Corollary 2, and Lemma V½ do not use note 19’s main theorem.
- Corollary 1 and Theorems H⁺ and H⁺⁺ use that main theorem and consequently depend indirectly on its proof, including its Lemma 4 and §5.

The correspondence table identifies sources of methods. It correctly warns that the external lemmas `no_lag`, `fourth_fast`, and `three_fast` assume finiteness of 7 and cannot simply be applied under \(H\).

**Multiples observation, M:328.** Restricting to \(d\ge2\) repairs the initialization exception. If \(d\mid x\) and \(s<t\) are visits of \(d\) and \(x\), respectively, then \(s\ge2\), and
\[
a(t+1)
=F_{t-1}(x)
\ge F_{t-1}(d)
\ge F_{s-1}(d)+1
=a(s+1)+1.
\]
The additional unit comes from the visit of \(d\) at \(s\).

The \(d=1\) counterexample is correct:
\[
s=1,\quad t=2,\quad a(s+1)=2,\quad a(t+1)=1.
\]

**Counting extra visits, M:331–332.** The unsupported “first visit/second visit” ordering has been removed correctly. The argument needs only two distinct occurrences of \(q\), not their chronological ranks.

The threshold correction is also correct, as established above. The unverified grid-optimum claim from J2:78–79 has appropriately been omitted.

**4. E4 constraints in §9.2 — CORRECT**

**Emitter classification, M:323–326.** Every infinite value at least 3 has an emitter divisor: repeatedly pass to an infinite proper divisor until none remains. Each emitter eventually outputs every sufficiently large integer exactly once, because its proper-divisor counts stabilize.

Under \(H\) and Corollary 1, a sufficiently large prime has exactly five visits. Distinct emitters give distinct deliveries, so there are at most five emitters. The E4/E5 split follows.

**Precedence constraint, M:331.** Suppose an extra occurrence of \(q\) is output by a multiple of \(d\in\{3,4,5,7\}\). If \(d\) had already output \(q\), the repaired multiples observation would force this later output to exceed \(q\). Therefore the extra occurrence precedes \(d\)’s delivery.

**Counting constraint, M:332.** For a sufficiently large prime \(q\le U_N\), source 3 has delivered \(q\) by \(N\). If its extra occurrence has also happened by \(N\), then
\[
C_N(q)\ge2.
\]
Consequently there are at most \(V_N+1\) such primes, by (0.6).

Along horizons with \(V_N<U_N^{0.94}\), this exceptional set has density zero among primes up to \(U_N\). For the remaining sufficiently large primes, the extra occurrence is later than \(N\). Its source cannot be divisible by 3, because that would require the extra occurrence to precede the already completed delivery by 3.

**Source restriction, M:333.** In E4, a value divisible by none of \(3,4,5,7\) is finite. Its exponent of 2 is at most one, and its odd prime factors are at least 11. Hence
\[
x=m\quad\text{or}\quad x=2m,
\]
with every prime factor of \(m\) at least 11.

These constraints do not determine the extra occurrence’s rank or give a uniform bound over its possible sources. The limitations stated at M:335–336 are appropriate.

**5. Proposition E5 — CORRECT**

The statement and proof at M:342–346 are valid.

Assume the eventual bounds in the proposition. Lemma 2′ excludes \(\alpha>1\), so \(1/2<\alpha\le1\). Set
\[
b=\alpha-\eta,\qquad
x'=2b/\alpha+\eta,\qquad
a=\beta x'+\eta.
\]
For sufficiently small positive \(\eta\),
\[
b>1/2,\qquad x'>1,\qquad 0<a<b,
\qquad 2b<\alpha x'.
\]
Indeed, as \(\eta\to0\), \(b\to\alpha\), \(x'\to2\), and \(a\to2\beta<\alpha\).

Let
\[
\mathcal P=\{p\text{ prime}:T^a<p\le T^b\}.
\]
By time \(x=1\), sources 3, 4, and 5 have delivered every member of \(\mathcal P\).

For completeness, the phrase “at most about \(T^{\beta x'}\)” correctly absorbs an emitter’s fixed offset: eventually its output is its own count plus a constant, and its finitely many earlier outputs are bounded. Since \(a>\beta x'\), neither 7 nor \(e\) has output a member of \(\mathcal P\) by time \(x'\), for sufficiently large \(T\).

In E5, all visits of sufficiently large primes are deliveries by these five emitters. Thus each \(p\in\mathcal P\) has count exactly 3 throughout \((n,n']\).

If \(p<q\) belong to \(\mathcal P\) and \(pq\notin A(n)\), sources 3, 4, and 5 deliver \(pq\) by \(n'\), because
\[
pq\le T^{2b}<T^{\alpha x'}.
\]
Its first three visits therefore occur in \((n,n']\), with outputs
\[
9,\ 10,\ 11.
\]
For large \(T\), output 11 is excluded. Hence every such product belongs to \(A(n)\).

There are \(T^{2b-o(1)}\) distinct products, whereas
\[
|A(n)|\le T^{1+o(1)}.
\]
The upper bound uses only \(H\) and Lemma 2′, as M:346 explicitly states; it does not require the additional lower-bound assumption from §§3–4. Since \(2b>1\), this is a contradiction.

The limitation at M:348 is accurate: Lemma V½ does not supply the strict exponent \(>1/2\), nor are the necessary slow bounds for 7 and \(e\) proved.

**6. Lemma S — CORRECT**

The proof at M:352–354 gives a constant uniform in both \(N\) and the nonemitter \(x\ge3\).

Choose \(B\) so that every occurrence of every prime at least \(B\) is a delivery by an emitter. A nonemitter \(x\) therefore never outputs such a prime.

The visits of \(x\) at positions at most \(N-1\) provide at least \(C_N(x)-1\) distinct outputs in \([1,F_N(x)]\). Thus
\[
C_N(x)-1
\le F_N(x)-\pi(F_N(x))+\pi(B-1).
\]
Using \(F_N(x)=P_N(x)+C_N(x)\) gives
\[
\pi(F_N(x))
\le P_N(x)+\pi(B-1)+1.
\]
One may take \(c_0=\pi(B-1)+1\); the manuscript’s looser choice \(B+1\) also works.

For \(x=14\), which is not an emitter because 7 is an infinite proper divisor,
\[
P_N(14)=C_N(1)+C_N(2)+C_N(7).
\]
Prime-counting inversion consequently gives
\[
C_N(14)\ll (C_N(7)+1)\log(C_N(7)+2),
\]
justifying M:356.

**7. History enumeration — WRONG as written; repairable by restoring “minimal”**

The necessary conditions at M:359 are correct. In particular, at the \(i\)-th emitter delivery of \(pq\), that emitter has already delivered \(q\), so the preceding count of \(q\) is at least \(i\).

The problem is M:360:

> “We listed all sequences \((c_j)\) with these properties up to the fifth delivery.”

S:58–64 greedily counts a delivery whenever the count permits another one, then stops as soon as five deliveries **can be assigned**. This enumerates minimal successful prefixes. An actual visit may instead be an extra visit even when it could have been assigned as a delivery.

A counterexample to the literal completeness claim is
\[
c=(1,1,2,3,3,3,4,5,5),
\]
with outputs
\[
9,10,12,14,15,16,18,20,21.
\]
For every \(e\ge22\), these outputs satisfy the stated local restrictions. Assign the five actual deliveries to indices
\[
(j_1,j_2,j_3,j_4,j_5)=(1,3,4,7,9).
\]
Then
\[
c_{j_i}\ge i\qquad(1\le i\le5).
\]
This history ends at its designated fifth delivery, but the program stops at its eight-term prefix.

For \(e=22\), one can also append another 5, obtaining a ten-term history ending with output 22 and assigning the fifth delivery to index 10. These are counterexamples to completeness under the **listed local conditions**, not examples of actual recurrence trajectories.

Independent enumeration allowing visits to remain extra reproduced:

| Emitter parameter | Minimal successful prefixes | Histories ending at a designated fifth delivery |
|---|---:|---:|
| \(e=22\) | 6 | 8 |
| Each integer \(23\le e<200\) | 6 | 7 |

The six displayed rows at M:364–369 are exactly the minimal successful prefixes. Their outputs and maximum output 20 are correct. J5:55 explicitly called them “minimal” sequences; that qualification was lost in English.

A sufficient replacement for M:360 is:

> We enumerated the minimal prefixes admitting indices \(j_1<\cdots<j_5\) with \(c_{j_i}\ge i\). No proper prefix already admits such indices. These prefixes need not end at the actual fifth delivery. For \(e\ge22\) there are six, and their largest output is 20.

M:372 should likewise say that **none of the outputs in these minimal prefixes** is a multiple of \(e\).

The obstruction to the proposed plan survives:

- The third displayed prefix has no output divisible by 7 and remains locally admissible for \(e=17,19\).
- Its outputs are also all smaller than every \(e\ge22\).
- The omitted extensions above occur after \(c_j\) has reached 5, hence after the last visit of \(q\). They add no earlier output usable by the stated charging plan.

The warning at M:374 that these are necessary local conditions, with no asserted realization at actual positions, is correct and should remain.

**8. English fidelity, status, and scope labels**

**Main proofs and status table — CORRECT.** The English reproduces the arguments of J1 and J2 with the reviewed corrections, while explicitly identifying the later generalization of Proposition C.

The changes from \(5\varepsilon\)-type losses in the Japanese proof to additive errors in the English clock formulation are justified by rescaling the underlying asymptotic error. The stronger quantitative consequences still use the strict slack between \(0.94\) and \(0.9399\).

Proposition E5 faithfully reproduces J4:20–34, with harmless clarification of the parameter range. Lemma S faithfully reproduces J5:20–25, with the useful restriction \(x\ge3\).

The substantive translation discrepancy is the omitted minimality qualification discussed above.

**Unused/unreviewed labels — CORRECT for the version read.** M:298–299 correctly separates §9 from the proofs in §§1–6 and distinguishes hand arguments from the history computation. Nothing in the main proofs depends on §9.

After incorporating this report, the pending-review statements at M:21 and M:298 should be updated to record confirmation of Proposition C and review of Proposition E5, Lemma S, and the E4 constraints. Other exploratory arguments should retain their appropriate unreviewed status.

The manuscript correctly leaves the recurrence of at least one of \(8,11,13\) open. No conjectural or computational observation in §9 has been promoted into a proved main result.

**9. Verification evidence and limits**

**PROVED:** The arguments above confirm general Proposition C, the threshold obstruction, the corrected multiples observation and E4 count, Proposition E5, and Lemma S.

**COMPUTATIONAL:** Both commands completed successfully, single-threaded:
```text
python3 -B note20_tables.py 10000
python3 -B independent_check.py
```
The supplied script reproduced both layouts, the threshold example, the pattern with 1034 primes and 1140 extra visits of 6, and its six minimal history prefixes.

The independent checker verified the manuscript’s table entries using exact fractions, enumerated histories while allowing optional extra visits, and independently reproduced:
\[
\begin{array}{c|rrrrrrrr}
N&3&4&5&6&7&8&11&13\\ \hline
10^3&33&27&26&25&25&23&21&15\\
10^4&147&123&111&111&104&94&89&73
\end{array}
\]
Its sequence computation was additionally cross-checked directly against the defining recurrence through \(t=500\).

**Verification not performed:** The default million-term run was not performed; the \(10^5\) and \(10^6\) rows at M:384–385 are therefore not independently confirmed in this review. This is a verification limitation, not a demonstrated error in those rows.

No Lean process, subagent, external write, or external priority search was used. No novelty claim is made. Local verification was completed by **2026-12-24 17:53:05 JST**.
