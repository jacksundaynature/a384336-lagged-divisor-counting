> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns Theorem H, Corollaries 1 and 2(a), Theorem H⁺, Lemmas A, B and B′ and Table 1 of note 20. **M** is an earlier text of these proofs in Japanese, which is not published; the line and section numbers with M are to that text. The published text is `notes/20_eight_eleven_thirteen.md`. The correction about dependencies is made in its §7. The method of note 20 comes from a pull request (lefttosolve2/open-math-agents#281431) that names the same family of models for its own proof, so the referee may not be independent of the source of the method. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

**Referee report**

**Verdict: PROVED.** Theorem H, both corollaries, and Theorem H⁺ follow by the stated paper arguments. The eleven-clock estimates and the ten-interval counting argument are valid. Theorem H and Corollary 2 use neither \(F_7\) nor note 19’s main theorem.

There is one dependency-wording correction in §7: the statement that note 19’s Lemma 4 and §5 are “not used” must distinguish direct use from indirect dependence through note 19’s main theorem. The remaining case in §9 is correctly stated, with a possible reduction of the exponent \(\varepsilon\) when passing from slowness of \(V_N\) to slowness of \(C_N(7)\).

References **M:L** below mean line L of the supplied `01_four_visits.md`. **N19**, **N16**, and **N17** denote the published notes.

**1. Dependencies of Theorem H and Corollary 2 — PROVED**

The dependency claims at M:8, 10, 241–242, and 307–308 are correct.

N19 places Lemma 1 after the declaration of \(F_7\), but its proof does not use that hypothesis. Its inputs are increasing outputs from a fixed source, deliveries by the prescribed members of \(\{3,4,5\}\), and source counting. The proof of Lemma 2 likewise uses no finiteness hypothesis.

The present argument independently replaces the consequences of \(F_7\) used later in N19:

- Finiteness of **8** supplies the five-visit cap.
- A temporarily assumed four-visit prime supplies Lemmas A and B.
- Finiteness of **11 and 13** supplies the obstruction in Lemma 7′.
- Proposition C supplies the contradiction.

Thus Theorem H and Corollary 2 require only the unconditional setup and facts from N19 §0–§1, including the independently known recurrence of 3, 4, and 5. They do not invoke N19’s Lemmas 3–7, Proposition 6, or final contradiction as black boxes.

The distinctions are:

| Result | Uses \(F_7\)? | Uses N19’s theorem that 7 recurs? |
|---|---|---|
| Theorem H | No | No |
| Corollary 1 | No | Yes |
| Corollary 2 | No | No |
| Theorem H⁺ | No | Yes, through Corollary 1 |

In particular, using the theorem that 7 recurs is different from assuming \(F_7\).

**2. Sections 0–3 — PROVED**

**Elementary facts, inversion, and the upper bound — CORRECT, M:20–54.**

The recurrence, fixed counts of 1 and 2, prime and product output formulas, deliveries, and source counting are reproduced correctly.

For Lemma 1, the outputs from visits to \(v\) at source positions at most \(N-1\) form a set \(L\) satisfying
\[
|L|\ge C_N(v)-1,\qquad L\subseteq[1,F_N(v)].
\]
Intersecting with the primes in \([5,y]\) gives
\[
|L\cap[5,y]\cap\mathbb P|
\ge \pi(y)-P_N(v)-3.
\]
Each such prime has the \(r\) prescribed deliveries and one additional occurrence from source \(v\), which is distinct from those \(r\) sources. Charging its \((r+1)\)-st visit to output \(r+3\) proves
\[
\pi(y)\le C_N(r+3)+P_N(v)+4.
\]
There is no use of \(F_7\).

The induction proving Lemma 2′ works through 13 exactly as stated. Every proper divisor is smaller than the value under consideration. If a count remains bounded, its asserted upper bound is immediate; otherwise prime-counting inversion applies. Since only eleven values are involved, their eventual bounds can share one threshold.

**The prime cap (0.8′) — PROVED, M:62–63.**

A prime’s sixth visit outputs 8. Once the last occurrence of 8 has passed, no sufficiently large prime can have a sixth visit. The bound \(a(t)\le t\) makes this a single cutoff applying to every visit of every sufficiently large prime.

The three recurring sources 3, 4, and 5 eventually deliver each sufficiently large prime, supplying the lower bound of three visits.

**Lemma A — PROVED, M:71–91.**

Fix a prime \(p\ge7\) with exactly four lifetime visits. The cutoff \(K\) can be fixed independently of \(N\), so every visit of \(pq\), for \(q\ge K\), occurs after the last visit of \(p\) and avoids output 8.

Consider \(q\le\lfloor U_N/p\rfloor\).

If \(C_N(q)\ge2\), its second visit outputs 4, giving at most \(V_N+1\) such primes.

Otherwise, let \(t\le N\) be the delivery of \(pq\) by 3. Since 3 delivered \(q\) earlier,
\[
C_{t-1}(q)=1.
\]
At the first visit \(t_1\le t\) of \(pq\), the output is
\[
7+C_{t_1-1}(q)\in\{7,8\}.
\]
Avoiding 8 forces \(C_{t_1-1}(q)=0\) and output 7. Consequently \(t_1<t\), and this output 7 lands by \(N\). This verifies the delicate strict inequality at M:85.

Thus
\[
\pi(\lfloor U/p\rfloor)\le V+C_N(7)+O(1).
\]
Lemma 1 gives
\[
\pi(\min(C_N(7),U))\le V+7.
\]
The two cases \(C_N(7)\ge U\) and \(C_N(7)<U\) therefore both imply
\[
V_N\ge U_N^{1-o(1)}.
\]
The estimates hold at every sufficiently large horizon, including when the cases alternate with \(N\).

**Lemma B — PROVED, M:93–108.**

Put \(M_N=\min(U_N,V_N)\). Lemma A gives
\[
M_N\ge U_N^{1-o(1)}.
\]

For \(q\le\lfloor M_N/p\rfloor\) with \(C_N(q)\le2\), both 3 and 4 have delivered \(pq\) by \(N\). At the later delivery \(t\),
\[
C_{t-1}(q)=2,\qquad k=C_{t-1}(pq)\ge1.
\]
The \(i\)-th visit of \(pq\) outputs
\[
6+i+C(q).
\]

If \(k=1\), the visit at \(t\) is the second and outputs 10.

If \(k\ge2\), the second product visit precedes \(t\). Its output is \(8+C(q)\), so avoiding 8 forces \(C(q)\ge1\) there. At the third product visit, which is at or before \(t\),
\[
C(q)\in\{1,2\},
\]
and the output is 10 or 11. Avoiding 11 forces 10.

The charged source visit is therefore genuinely at a position at most \(N\). Source counting correctly permits its successor position to be \(N+1\).

Together with the primes having at least three visits,
\[
\pi(\lfloor M/p\rfloor)\le Z+C_N(10)+O(1).
\]
Since
\[
P_N(10)=5+Z,
\]
Lemma 1 yields
\[
\pi(\min(C_N(10),M))\le2Z+9.
\]
The stated two-case inversion proves
\[
Z_N\ge M_N^{1-o(1)}\ge U_N^{1-o(1)}.
\]

**Lemma B′ — PROVED, M:110–115.**

For a fixed five-visit prime \(p_0\), the corresponding output formula is
\[
7+i+C(q).
\]
There are again at least two product visits by the later delivery \(t\). The first outputs \(8+C(q)\); avoidance of 8 forces \(C(q)\ge1\). The second therefore outputs 10 or 11, and avoidance of 11 forces 10.

The same counting and inversion establish
\[
Z_N\ge \min(U_N,V_N)^{1-o(1)}.
\]
Lemma A is not needed.

**Uniformity at the eleven times — PROVED, M:121–140 and 201–203.**

Fix \(0<\varepsilon<1\). From (F) and Lemma 2′, choose one \(N_\varepsilon\) such that, for every \(N\ge N_\varepsilon\),
\[
V_N,Z_N\ge U_N^{1-\varepsilon},
\qquad
C_N(v)\le U_N^{1+\varepsilon}\quad(3\le v\le13).
\]

At every clock used in Table 1,
\[
1.5\le x\le2.7,\qquad
U_n=\lceil T^x\rceil,\qquad n\ge T^x\ge T.
\]
Hence \(T\ge N_\varepsilon\) places all eleven clocks beyond that common threshold.

Moreover,
\[
V_n,Z_n\ge T^{x(1-\varepsilon)}
\ge T^{x-3\varepsilon}.
\]
Using \(\lceil T^x\rceil\le2T^x\), for sufficiently large \(T\),
\[
C_n(v)\le (2T^x)^{1+\varepsilon}
\le T^{x+4\varepsilon}.
\]
The fixed factor introduced by summing eleven counts is absorbed by another \(T^\varepsilon\), giving
\[
|A(n)|\le1+\sum_{v=3}^{13}C_n(v)
\le T^{x+5\varepsilon}.
\]

Thus the stated constants \(3\varepsilon,4\varepsilon,5\varepsilon\) are sufficient. There is no unresolved exchange of limits.

For arbitrary positive clock exponents outside this range, the sentence “\(T\ge N_\varepsilon\)” and these numerical constants would need adjustment. All applications here lie in the stated range. A general version follows by shrinking the underlying error parameter according to the fixed clock exponents.

**Lemma 7′ — PROVED under \(H\) and (F), M:144–159.**

By the first-clock delivery bounds,
\[
3\le C_n(p),C_n(q)\le5.
\]
By the second-clock bounds, a fresh product \(pq\notin A(n)\) has at least three visits in \((n,n']\).

If neither prime is visited in that interval, put
\[
\sigma=C_n(p)+C_n(q)\in\{6,7,8,9,10\}.
\]
The first three product outputs are
\[
3+\sigma,\quad4+\sigma,\quad5+\sigma.
\]
For the five possible sums these are
\[
(9,10,11),\ (10,11,12),\ (11,12,13),\
(12,13,14),\ (13,14,15).
\]
Every case contains forbidden output 11 or 13.

The conclusion is correctly a visit of either prime, rather than necessarily its fourth visit. Since both counts were already at least three at \(n\), any such visit is nevertheless its fourth or later.

**3. Table 1 and Proposition C — PROVED**

**Table 1 — all entries CORRECT, M:165–193.**

I independently generated the ten unordered pairs and computed the following values using exact arithmetic.

| \(k\) | Interval \((x_k,x_{k+1})\) | Pair | \(s_k\) | \(s_k-x_k\) | \(x_{k+1}-s_k\) |
|---|---|---|---:|---:|---:|
| 1 | \((1.500,2.050)\) | \((1,1)\) | 2.000 | 0.500 | 0.050 |
| 2 | \((2.050,2.150)\) | \((1,2)\) | 2.100 | 0.050 | 0.050 |
| 3 | \((2.150,2.205)\) | \((2,2)\) | 2.200 | 0.050 | 0.005 |
| 4 | \((2.205,2.250)\) | \((1,3)\) | 2.210 | 0.005 | 0.040 |
| 5 | \((2.250,2.320)\) | \((2,3)\) | 2.310 | 0.060 | 0.010 |
| 6 | \((2.320,2.400)\) | \((1,4)\) | 2.331 | 0.011 | 0.069 |
| 7 | \((2.400,2.425)\) | \((3,3)\) | 2.420 | 0.020 | 0.005 |
| 8 | \((2.425,2.500)\) | \((2,4)\) | 2.431 | 0.006 | 0.069 |
| 9 | \((2.500,2.600)\) | \((3,4)\) | 2.541 | 0.041 | 0.059 |
| 10 | \((2.600,2.700)\) | \((4,4)\) | 2.662 | 0.062 | 0.038 |

All sums are distinct, every interval contains exactly its assigned sum, and
\[
\delta=0.005
\]
is attained in rows 3, 4, and 7. Also
\[
\max_i b_i=1.331<1.5=x_1.
\]

The prime-pool lower bounds are valid. For \(i\ge2\), Chebyshev’s bound dominates the subtraction of \(T^{b_{i-1}}\), because \(b_{i-1}<b_i\). For \(P_1\), directly use
\[
|P_1|=\pi(T)-\pi(B-1).
\]
Thus all four pools satisfy \(|P_i|\ge T^{b_i-\varepsilon}\) for sufficiently large \(T\).

**Proposition C, Step 1 — CORRECT, M:211–213.**

If two distinct primes in the assigned pools both miss \(I_k\), Lemma 7′ forces their product into \(A(n_k)\). Its hypotheses hold because
\[
\max(b_i,b_j)<x_k,\qquad b_i+b_j<x_{k+1}.
\]
The choice \(\varepsilon=10^{-4}\) satisfies every required strict margin.

**Step 2, assignment of a size — CORRECT, M:215–225.**

For \(i<j\), unique factorization and disjoint pools give
\[
|N_i^{(k)}||N_j^{(k)}|\le T^{x_k+5\varepsilon}.
\]
Dividing by the pool sizes gives
\[
\frac{|N_i^{(k)}|}{|P_i|}
\frac{|N_j^{(k)}|}{|P_j|}
\le T^{x_k-s_k+7\varepsilon}
\le T^{-0.0043}.
\]
At least one ratio is therefore at most \(T^{-0.00215}<1/3\).

For \(i=j\), distinct unordered pairs give distinct products, so
\[
\binom{|N_i^{(k)}|}{2}\le T^{x_k+5\varepsilon}.
\]
Consequently
\[
\frac{|N_i^{(k)}|}{|P_i|}
\le3T^{(x_k-s_k)/2+3.5\varepsilon}
\le3T^{-0.00215}<\frac13.
\]
The constants and exponent losses in the manuscript are correct.

**Step 3, pigeonhole and intersection — CORRECT, M:227–230.**

Ten interval assignments to four sizes force one size to receive at least three assignments, since \(10>4\cdot2\).

Assignment alone would not ensure that the same prime visits all three intervals. The manuscript correctly supplies the necessary intersection argument:
\[
|N_i^{(k_1)}\cup N_i^{(k_2)}\cup N_i^{(k_3)}|
<|P_i|.
\]
Hence some single prime \(p\in P_i\) visits all three intervals.

Assignments may depend on \(T\). The argument works separately for every sufficiently large \(T\), so no fixed assignment across different \(T\) is required.

**Step 4, six visits — CORRECT, M:232–233.**

Every prime in every pool has already received three distinct deliveries by \(n_1\). The selected prime then visits three pairwise disjoint intervals after \(n_1\). The half-open endpoints ensure that one visit cannot serve two intervals.

It therefore has at least six lifetime visits, contradicting (0.8′).

This proves Proposition C by a hand argument. Exhaustive enumeration of assignments is supplementary.

**4. Section 6 conclusions — PROVED**

**Theorem H — PROVED, M:239–242.**

Any four-visit prime must be at least 7: 2 has two visits, while 3 and 5 recur. Lemmas A and B make both \(V\) and \(Z\) fast relative to \(U\), contradicting Proposition C.

The conclusion excludes every four-visit prime, including those below the eventual cutoff \(B_0\).

**Corollary 1 — PROVED, M:244–249, using N19’s main theorem.**

Recurrence of 7 makes it an additional source delivering every sufficiently large integer. Every sufficiently large prime therefore receives four distinct deliveries from 3, 4, 5, and 7.

Its total visit count is at least four and at most five. Theorem H excludes four, leaving exactly five. Its fifth visit outputs 7 by the prime output formula.

The finitely many exceptions correctly accommodate the small recurring primes.

**Corollary 2 — PROVED, M:251–255, independently of N19’s main theorem.**

Assume
\[
C_N(7)\ge U_N^{1-o(1)}.
\]
Lemma 1 with \(r=1,v=7\) gives
\[
\pi(\min(C_N(7),U_N))\le V_N+7,
\]
and hence \(V_N\ge U_N^{1-o(1)}\).

Its application with \(r=2,v=7\) then gives
\[
\pi(\min(C_N(7),U_N,V_N))\le Z_N+7,
\]
so \(Z_N\ge U_N^{1-o(1)}\). Proposition C contradicts these two conclusions.

The quantifier negation at M:252 is exact:
\[
\neg\bigl[\forall\varepsilon>0\ \forall N\gg1,\
C_N(7)\ge U_N^{1-\varepsilon}\bigr]
\]
means that some fixed \(\varepsilon>0\) gives strict failure at arbitrarily large, hence infinitely many, horizons.

**Theorem H⁺ — PROVED, M:257–260.**

Corollary 1 supplies a fixed five-visit prime \(p_0\ge7\). If \(V_N\ge U_N^{1-o(1)}\), Lemma B′ yields
\[
Z_N\ge\min(U_N,V_N)^{1-o(1)}
\ge U_N^{1-o(1)}.
\]
Proposition C again gives a contradiction. Negating the eventual lower bound produces exactly the stated infinite subsequence of slow \(V\)-horizons.

**5. Correspondence table and remaining case — PROVED, with a wording correction**

**Correspondence table — CORRECT as a table of ingredients and adaptations, M:266–286.**

The unchanged rows reproduce the indicated facts from N19. The changed rows accurately describe:

- the prime cap changing from four to five visits;
- the upper-bound induction extending through 13;
- Lemma A forcing output 7 instead of 8;
- Lemma B forcing output 10 alone;
- Lemma B′ using the first two product visits;
- Lemma 7′ allowing prime-count sums through 10 and using forbidden outputs 11 and 13;
- Proposition C replacing two sizes and three intervals by four sizes and ten intervals.

The external declarations `no_lag`, `fourth_fast`, and `three_fast` themselves have \(F_7\) hypotheses. Their names in this table identify the source method; they are not directly applicable theorems under \(H\). The independent paper proofs above correctly replace them.

Likewise, the sharper \(o(1)\) estimates come from the paper’s inversion arguments. They are not obtained by converting the external Lean proof’s fixed exponent losses into vanishing losses.

**Dependency-wording correction, M:288.**

The sentence translated as

> “Not used: … note 19’s Lemma 4 and the argument of §5”

needs qualification. It is correct for Theorem H and Corollary 2. Corollary 1 and Theorem H⁺ depend on N19’s main theorem, whose proof uses those parts.

A precise replacement is:

> Theorem H and Corollary 2 do not use note 19’s Lemma 4 or §5. Corollary 1 and Theorem H⁺ use note 19’s main theorem, and therefore depend indirectly on its proof.

This is an expository dependency issue, not a gap in any theorem. The dependency table at M:8–11 already states the distinction correctly.

The comparison with N17’s Theorem D at M:289–290 is also correct: the hypotheses differ, while the “all but finitely many primes” conclusion is stronger than “infinitely many primes.”

**Remaining case — CORRECT, M:314–315.**

Any hypothetical instance of \(H\) must satisfy:

\[
\text{every sufficiently large prime has exactly five lifetime visits},
\]
and
\[
\exists\varepsilon>0\quad
V_N<U_N^{1-\varepsilon}
\quad\text{for infinitely many }N.
\]

The parenthetical “therefore \(C_N(7)\)” is justified on the same subsequence, after possibly shrinking \(\varepsilon\). Indeed,
\[
\pi(\min(C_N(7),U_N))\le V_N+7.
\]
At sufficiently large horizons where \(V_N<U_N^{1-\varepsilon}\), Chebyshev’s lower bound excludes \(C_N(7)\ge U_N\). Inverting the remaining inequality gives
\[
C_N(7)\ll(V_N+8)\log(V_N+9)
\le U_N^{1-\varepsilon+o(1)}
<U_N^{1-\varepsilon/2}.
\]
Replacing \(\varepsilon\) by \(\varepsilon/2\) makes both counts slow at those horizons.

Thus §9 correctly identifies necessary properties of any remaining counterexample. It does not prove that such a configuration exists, and it does not yet prove that one of 8, 11, and 13 recurs. The exploratory assertions at M:317–322 are not inputs to the reviewed proofs; their stated unrefereed or conjectural status should remain.

**Verification evidence and limits**

**PROVED:** The arguments above establish all requested theorem and corollary claims from their stated inputs.

**NUMERICAL, supplementary:** The independent program `independent_check.py` completed with exit status 0. It checked:

- all ten table rows using exact arithmetic, including every gap and the chosen \(\varepsilon\);
- all 64 allowed assignments: 32 have maximum load 3, and 32 have maximum load 4;
- all five possible values of \(\sigma\) in Lemma 7′;
- nondecreasing local count profiles through product-visit length 12 for Lemmas A, B, and B′, finding respectively 2, 3, and 1 admissible profiles and no counterexample.

The supplied `tabcheck.py` also completed with exit status 0.

**Textual verification:** All 33 declaration-name occurrences, representing 32 distinct names, in M §7 occur in N19’s correspondence table and in the identified external Lean text. That text’s SHA-256 matches N19’s identification. No Lean compilation or execution was performed.

**Prior-work scope:** Local comparison and targeted searches covered the published notes at commit `95f283d1b39aa0367819cc36b116945b28d409ed`, completed by **2026-12-24 17:19:33 JST**. I conducted no fresh external priority search and make no global novelty claim.
