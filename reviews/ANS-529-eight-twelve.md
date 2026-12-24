> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the proof of Theorem D of note 17: if 8 and 12 both occur finitely often in A384336, infinitely many primes are visited exactly five times. “D” is an earlier text of the proof in Japanese, which is not published, and “B” is the unpublished second version of the proof of Theorem B of note 16; the line references with D and B are to these texts. The published text is `notes/17_eight_or_twelve_conditional.md`. The two clarifications that the report suggests for D are made there. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

**Referee report**

**Verdict: PROVED.** Theorem D follows from Theorem B and the stated inputs (K1)–(K4), without exhaustive computation. The replacement of the fourth emitter by 7 is valid throughout the argument. The reformulation is correct, with a scope clarification concerning “exactly five visits.”

References below use:

- **D**: the first version of the manuscript (in Japanese, unpublished).
- **B**: the corrected proof of Theorem B (second version of the manuscript, unpublished).
- **N**: note 16, `notes/16_seven_disjunctions.md`.

**1. Statement and reformulation**

**PROVED — D:9–10.** If 8 and 12 each occur finitely often, infinitely many primes have total lifetime visit count exactly five.

**CORRECT, with a scope clarification — D:11.** The equivalent disjunction is
\[
\boxed{
8\text{ occurs infinitely often},\quad\text{or}\quad
12\text{ occurs infinitely often},\quad\text{or}\quad
\#\{t:a(t)\text{ is prime and }a(t+1)=7\}=\infty .
}
\]

The justification needs both directions. Apart from finitely many initial positions, a prime’s \(j\)-th visit outputs \(j+2\). Consequently, prime-to-7 transitions correspond to fifth visits and detect primes visited **at least** five times.

Under finiteness of 8, only finitely many primes can receive a sixth visit: each such visit produces an occurrence of 8, at a distinct successor position. Hence, under that hypothesis, infinitely many fifth visits imply infinitely many primes with **exactly** five lifetime visits.

Thus the full disjunction is equivalent to Theorem D. The two third alternatives should not be presented as unconditionally interchangeable without explaining the finite-8 hypothesis.

Suggested replacement for D:11:

> If 8 occurs only finitely often, only finitely many primes receive a sixth visit. Under this hypothesis, infinitely many primes have exactly five visits if and only if infinitely many prime-to-7 transitions occur.

This repairs the explanatory omission; it does not change the theorem.

**2. Review of the proof chain**

| Step | Reference | Verdict |
|---|---|---|
| Theorem B forces infinitely many occurrences of 7 when 12 is finite | D:18,23 | **CORRECT** |
| Recurring 7 is an emitter, with output shift \(b_7=2\) | D:19 | **CORRECT** |
| Large primes have at most four visits under the contradiction hypothesis | D:22–24 | **CORRECT** |
| Exactly four emitters, \(E=\{3,4,5,7\}\), and exactly four visits per large prime | D:25 | **CORRECT** |
| Finiteness of 11, 13 and 17 | D:26 | **CORRECT** |
| Hand proof of properties (i), (ii) | D:28–40 | **PROVED** |
| Unique complete \(2q\) history after also forbidding 17 | D:42 | **PROVED**, by the additional hand argument below |
| Pair bound with 11 forbidden and 7 allowed | D:47–52 | **CORRECT** |
| Count estimates and inversion of the pair bound | D:53–56 | **CORRECT** |
| \(Z\ge\pi(U)-O(1)\) and lower bounds for the three core emitters | D:58–60 | **CORRECT** |
| 7 eventually delivers each large prime last | D:62–65 | **CORRECT** |
| A core emitter must deliver \(2q\) later, yielding the contradiction | D:66–67 | **CORRECT** |

The details establishing these verdicts follow.

**Structure — D:19–26.**

Assume that 8 and 12 occur finitely often and that only finitely many primes have exactly five visits.

Theorem B forces 7 to recur. Its only proper divisor is 1, whose eventual count is 3, so its \(j\)-th visit outputs \(j+2\). Thus 7 is an emitter and
\[
f_7(t)=C_t(7)+2.
\]

Finiteness of 8 excludes sixth visits for sufficiently large primes. Removing the finitely many primes with exactly five visits leaves at most four visits per sufficiently large prime.

Every emitter delivers every sufficiently large prime. Since 3, 4, 5 and 7 are already emitters, these four deliveries exhaust each large prime’s lifetime. Any additional emitter would force a fifth visit, contradicting the eventual four-visit bound. Therefore
\[
E=\{3,4,5,7\}.
\]

Every recurring value at least 3 has an emitter among its divisors: choose a minimal recurring divisor. None of 11, 13 or 17 is divisible by an element of \(E\), so all three occur finitely often.

All subsequent forbidden-output arguments use a fixed finite set. Taking \(q\) sufficiently large places every relevant source visit after its last occurrence, using \(a(t)\le t\), as in B:35.

**The hand lemma — D:28–40.**

This lemma is used in the context of §1, including the forbidden outputs \(8,11,12,13\).

For visits of \(2q\), write
\[
y_j=4+c_j+j,\qquad
0\le c_1\le c_2\le\cdots\le4.
\]
The four delivery ranks satisfy
\[
j_1<j_2<j_3<j_4,\qquad c_{j_k}\ge k.
\]
Thus consecutive outputs increase by at most 5. Also,
\[
y_1\le9,\qquad y_{j_4}\ge12.
\]

Let \(r\) be the first rank with \(y_r\ge11\). It exists and is at least 2. Since 11, 12 and 13 are forbidden,
\[
y_r\ge14.
\]
The increment bound gives \(y_{r-1}\in\{9,10\}\).

If \(y_{r-1}=9\), the increment must equal 5, forcing
\[
c_{r-1}=0,\quad c_r=4,\quad r-1=5.
\]
Then \(c_4=0\), so \(y_4=8\), impossible.

If \(y_{r-1}=10\), the increment is at least 4, so \(c_{r-1}\le1\).

- If \(c_{r-1}=0\), then \(r-1=6\), again forcing \(y_4=8\).
- Hence \(c_{r-1}=1\), so \(r-1=5\) and \(c_6=4\).

Now \(c_1,\ldots,c_5\le1\). Avoiding
\[
y_4=8+c_4=8
\]
forces \(c_4=1\), while avoiding
\[
y_3=7+c_3=8
\]
forces \(c_3=0\). Monotonicity therefore gives
\[
(c_1,\ldots,c_6)=(0,0,0,1,1,4).
\]

This proves **(i)**. Moreover, the second delivery requires \(c\ge2\), which first becomes possible at rank 6. Thus
\[
j_2,j_3,j_4\ge6,
\]
and all three occur with \(c=4\). This proves **(ii)**.

No history-length cutoff or computation enters this argument.

**Uniqueness — D:42.**

The preceding argument gives the first six counters. Since \(j_2\ge6\), distinctness of the delivery ranks forces \(j_4\ge8\). Therefore ranks 7 and 8 exist, with counter 4.

A ninth visit would output
\[
4+4+9=17,
\]
which is forbidden. Hence the complete history is exactly
\[
\begin{aligned}
c&=(0,0,0,1,1,4,4,4),\\
y&=(5,6,7,9,10,14,15,16).
\end{aligned}
\]
Its delivery-rank sets are exactly
\[
(4,6,7,8),\qquad(5,6,7,8).
\]

Thus uniqueness also has a hand proof. Theorem D itself needs only (i) and (ii).

**The pair bound — D:47–56.**

Set
\[
\ell_N=\min\{U,V,Z,C_N(7)\}.
\]
For sufficiently large primes \(p<q\le\ell_N\), (K1) ensures that all four deliveries to each prime have landed by position \(N-1\). These are their complete lifetimes.

The first visit of \(pq\) cannot follow all eight prime visits: it would output
\[
3+4+4=11.
\]
Therefore that first visit precedes their joint completion, and its successor lies within horizon \(N\). Its output is at most 10 and differs from 8, so it belongs to
\[
\{3,4,5,6,7,9,10\}.
\]
Distinct prime pairs give distinct source positions and hence distinct successor positions. This proves D:52. For a formula valid without qualifications on small arguments, write its left side as
\[
\binom{\max\{\pi(\ell_N)-K,0\}}2.
\]

The replacement of the forbidden value 7 in Theorem B by forbidden value 8 is handled correctly: the right side now includes \(C_N(7)\), rather than \(C_N(8)\).

By (K2),
\[
V,Z=O(U\log U).
\]
The proper-divisor counts used in (K3) are correctly listed:
\[
P_N(6)=5+U,\quad P_N(7)=3,\quad
P_N(9)=3+U,\quad P_N(10)=5+Z.
\]
They bound the right side by \(O(U\log^2U)\). Consequently,
\[
\pi(\ell_N)=O(\sqrt U\log U),
\qquad
\ell_N=O(\sqrt U\log^2U).
\tag{1}
\]

The corrected count-based horizon argument from Theorem B remains valid.

**Core-emitter lower bounds — D:58–62.**

For every sufficiently large prime \(q\le U_N\), emitter 3 has delivered \(q\) by \(N-1\). Property (i) puts the first visit of \(2q\) before the first visit of \(q\); that visit outputs 5. Distinct \(q\) give distinct successor positions within horizon \(N\). Hence
\[
Z\ge\pi(U)-O(1)\gg\frac{U}{\log U}.
\]
Using (K2),
\[
V+3\ge\pi(\min(U,Z))
       \gg\frac{U}{\log^2U}.
\]
Thus
\[
\min(U,V,Z)\gg\frac{U}{\log^2U}.
\tag{2}
\]

Comparing (1) and (2), eventually \(\ell_N=C_N(7)\), and
\[
\frac{\min(U,V,Z)}{C_N(7)}
\gg\frac{\sqrt U}{\log^4U}\longrightarrow\infty.
\]
The same separation holds for the emitter frontiers, whose differences from the counts are constants.

**Final delivery-time contradiction — D:64–67.**

Let \(t\) be the source position where 7 delivers a sufficiently large prime:
\[
a(t)=7,\qquad a(t+1)=q,\qquad
f_7(t)=q=C_t(7)+2.
\]
As \(q\to\infty\), these times tend to infinity.

At horizon \(t\), all three core frontiers exceed \(q\). Their deliveries of \(q\) have therefore landed already. The landing at \(t+1\) is \(q\)’s fourth and final visit.

Property (ii) puts three emitter deliveries of \(2q\) after that final visit. Each emitter delivers \(2q\) only once, so at least one such delivery belongs to some \(M\in\{3,4,5\}\). It has not occurred at horizon \(t\), giving
\[
C_t(M)\le f_M(t)<2q.
\]
But
\[
2q=2(C_t(7)+2)=O(\sqrt{U_t}\log^2U_t),
\]
whereas (2) gives
\[
C_t(M)\gg\frac{U_t}{\log^2U_t}.
\]
These inequalities contradict \(U_t\to\infty\).

There is no remaining timing gap. This completes the proof of Theorem D.

**3. Computational dependence and reruns**

**PROVED:** D:13 correctly states that exhaustive computation is unnecessary. The proof uses Theorem B, (K1)–(K4), and elementary bounds for the prime-counting function. It is a paper proof using established inputs; this review does not constitute a Lean formalization of D.

**NUMERICAL — required rerun.** I ran `check_D.py` successfully. Its output was byte-identical to `check_D.txt`:

```text
c = (0, 0, 0, 1, 1, 4, 4, 4) y = (5, 6, 7, 9, 10, 14, 15, 16) | delivery sets: 2 | deliveries 2-4 at c = 4 in all of them: True
histories: 1
```

Inspection confirms that it shares no code with `hist812*.py`. It enumerates nondecreasing counters and all four-rank delivery assignments for lengths 1 through 14. Its forbidden-value construction extends far enough: all examined outputs are at most 22.

**NUMERICAL — independent audit.** My separate `independent_audit.py` uses a forward visit/delivery automaton, with no imports from the supplied programs.

| Forbidden outputs | Lengths examined | Accepted counter profiles | Delivery assignments | Violations of (i) | Violations of (ii) |
|---|---:|---:|---:|---:|---:|
| \(8,11,12,13\) | 1–14 | 7 | 672 | 0 | 0 |
| \(8,11,12,13,17\) | 1–14 | 1 | 2 | 0 | 0 |

These finite checks support the hand argument. The hand argument supplies the unrestricted conclusions.

I also reran `hist812c.py`; its complete output was byte-identical to the supplied `hist812c.txt`. I inspected `hist812d.py` and its supplied output but did not rerun it or the large labelled enumeration.

**4. Meaning of the local-model tables**

**CORRECT — D:78–105.** The document explicitly describes these as necessary-condition models:

- D:78 labels the section accordingly.
- D:103 states that surviving histories are not claimed to occur in the actual sequence.
- D:104 identifies omitted source families.
- D:105 distinguishes output sequences from delivery assignments.

The models relax the actual recurrence by allowing extra composite visits and imposing only selected delivery-order and output restrictions. A surviving model history therefore does not prove realizability, or disprove a stronger theorem about the sequence.

The unlabelled-state reduction in D:99 is valid for the stated model. Each emitter’s completed deliveries form an initial segment of the ordered families. The corresponding emitter sets are nested, and their cardinalities determine them up to permutation. Since the transitions impose no further emitter-specific condition, the reduction preserves this abstract model.

The numerical scope in D:94–96 is appropriately finite: the 19 admissible \(e\le60\), together with \(e=1009\). The phrase “all tested” must be retained; these computations alone do not establish a statement for every \(e\ge22\).

One explanatory qualification would improve D:80:

> Either alternative in (ii″) supplies the late-delivery step of §3(c), once the required frontier separation has been established.

The late-delivery condition alone does not establish the preceding count bounds. D:109–113 already recognizes this obstacle in the unresolved branches.

**5. Scope of the conclusions**

- **PROVED:** Theorem D, including the equivalent three-way disjunction after the clarification above.
- **PROVED:** Properties (i), (ii), and the unique four-visit \(2q\) history under the stated forbidden outputs.
- **NUMERICAL:** The finite local-model enumerations and the rerun results reported above.
- **CONJECTURE/HEURISTIC:** The prospective extensions in D:111 and D:115–117 remain exploratory.
- **Not proved:** That 8 or 12 must occur infinitely often.

I did not repeat the historical resource measurements or the external searches reported in D:119–129. No novelty claim is made here, and no new Lean run was performed.
