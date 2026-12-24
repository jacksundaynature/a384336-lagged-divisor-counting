> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns `notes/21_eight_finite_four_slow.md`. The line numbers are those of the version that the referee read, not of the published text. After the report the repair of its Section 1 (the windows for a single prime) and the clarification of its Section 7 (the recurrence of A124056) were made in the note, and the status texts and references were updated. The method comes from a pull request (lefttosolve2/open-math-agents#281431, by @Valdemar1703) that names the same family of models for its own proof, so the referee may not be independent of the source of the method. References to internal files are replaced by short descriptions; the mathematics and the verdicts are unchanged. "The supplied checker" is `programs/check_note21.py`. The referee's program `independent_audit.py` is not included.

**Verdict: Theorem S and Corollaries S1–S2 are PROVED after one minor repair to the probability-space definition. Remark S3 also gives a valid second proof for A124056, with the recurrence clarification below.**

All line references are to the supplied `21_eight_finite_four_slow.md`, unless another file is named.

| Requested item | Verdict |
|---|---|
| Lemma 7(b), including composite elements of \(D(s)\) | **PROVED** |
| Lemma P: grid placement and \(\sigma\ge2k(s)\) | **PROVED** |
| Lemma F: inversion at one good point | **PROVED** |
| Lemma K | **GAP as written; repaired below, then PROVED** |
| Case analysis, including \(g=11\) and \(h=13\) | **PROVED** |
| Order \(\kappa\to\rho\to T\) | **PROVED** |
| Theorem S and Corollaries S1–S2 | **PROVED after the setup repair** |
| Remark S3: transfer to A124056 | **PROVED with the adapted recurrence; “same statements” needs clarification** |

No substantive counterexample to the mathematical conclusions was found.

**1. Probability-space repair and the limit framework**

Line 49 requires the prime windows to be disjoint and to “lie in \((0,t)\).” For \(k=1\), however, the sum condition gives \(b_1=t\), so
\[
W_1=(t-\rho/6,t+\rho/6)
\]
cannot lie in \((0,t)\). Thus the singleton application invoked in Lemma K is unavailable under the literal definition.

This is a repairable setup **GAP**. Replace the last sentence of line 49 by:

> Take \(\rho\) small enough that the windows are positive and pairwise disjoint. For \(k=2\), also require them to lie in \((0,t)\).

For \(k=1\), the window centered at \(t\) is valid. Its sampled exponent satisfies \(|S-t|<\rho/6\), and all required time points remain in \((0,4)\) after shrinking \(\rho\). No subsequent estimate requires the singleton prime exponent to be below \(t\).

For clarity, the finite probability space is
\[
\mathcal P_i(T)=
\{p\text{ prime}:T^{b_i-\rho/6}<p<T^{b_i+\rho/6}\},
\qquad
\Pr(p_i=p)=\frac{1}{pZ_i(T)},
\]
where
\[
Z_i(T)=\sum_{p\in\mathcal P_i(T)}\frac1p.
\]
Mertens’ theorem gives
\[
Z_i(T)\longrightarrow
\log\frac{b_i+\rho/6}{b_i-\rho/6}>0.
\]
Consequently these spaces are nonempty for all sufficiently large \(T\). Disjoint windows make the tuple recoverable from its product, giving
\[
\Pr(P)\le \frac KP.
\]
The interval-probability bound \(6\ell/\rho+o(1)\) holds uniformly over subintervals of each fixed window, including intervals chosen after conditioning on the other prime.

The limit construction at lines 35–43 is **CORRECT**. Helly selection applies to the finite family of monotone functions on compact subintervals. The finitely many possible sets \(D(u)\) are measurable, so almost every point has the stated continuity and density properties.

To justify the uniform part of (1), put
\[
E=\{u:D(u)=D(t)\}.
\]
At a density point,
\[
|[t-2\rho,t+2\rho]\setminus E|=o(\rho).
\]
For fixed \(\kappa\), this is smaller than \(\kappa\rho\) when \(\rho\) is sufficiently small. Every interval \([u-\kappa\rho,u]\), with \(u\in[t-\rho,t+\rho]\), therefore meets \(E\). Monotonicity gives the required lower bound. Continuity and the finitely many positive slow-value gaps give the common upper bound.

The grid can be translated to avoid the countable exceptional set of convergence points. It is fixed before drawing the primes.

**2. Lemma 7(b), lines 55–67 — PROVED, including composite sources**

Here is an explicit counting argument for the skipped outputs.

Fix \(v\ge3\), let \(m=C_N(v)\), and let \(L_N(v)\) consist of the outputs of visits of \(v\) at source positions at most \(N-1\). Strict increase gives
\[
|L_N(v)|\ge m-1.
\]
Every such output is at most
\[
F_N(v)=m+P_N(v).
\]
Hence
\[
\bigl|[1,F_N(v)]\setminus L_N(v)\bigr|
\le P_N(v)+1.
\]
In particular, among the integers up to \(C_N(v)-1\), at most \(P_N(v)+1\) have not been output by \(v\) at actual positions at most \(N\).

This argument includes the initial missing integers and avoids an endpoint ambiguity between a source visit at \(N\) and its output at \(N+1\).

For \(v\in D(t)\), all proper divisors at least 3 are slow. The contributions of 1 and 2 are bounded, so at
\[
N=\operatorname{time}(x_{j+2})
\]
equation (1) gives
\[
P_N(v)\le T^{t-c+o(1)}.
\]
Meanwhile,
\[
C_N(v)\ge T^{x_{j+2}-2\kappa\rho+o(1)}
       =T^{x_{j+1}+2\kappa\rho+o(1)}.
\]
Since \(P<T^{x_{j+1}}\), this count exceeds \(P\) by a fixed power of \(T\).

For each fixed grid cell, the probability that \(P\) belongs to its exceptional output set is at most
\[
K\,T^{t-c+o(1)}T^{-(t-\rho)}
=T^{\rho-c+o(1)}=o(1).
\]
There are finitely many relevant cells and finitely many sources. Their union still has probability \(o(1)\). Part (a) excludes an earlier occurrence of \(P\), so the guaranteed output positions lie in \(J\).

For example, if \(14\in D(t)\), then 7 is slow and
\[
P_N(14)=5+C_N(7).
\]
Thus composite source 14 has precisely the required bound; it need not be an emitter.

The surrounding parts of Lemma 7 are also valid after the singleton setup repair:

- In (a), first outputs belong to a fixed finite set, giving at most \(T^{x_{j-1}+o(1)}\) previously visited products. The atom bound then gives \(T^{-\eta+o(1)}\).
- In (c), condition on one prime factor. Its at most five visits intersect at most fifteen intervals \(J_j\). Keeping the other prime random gives failure probability at most \(360\kappa+o(1)\) for that factor.
- In (d), occurrences of each slow output bound the number of products that can produce it. The same atom estimate makes this an \(o(1)\) event. Large products cannot output the finite value 8.

These are finite sampling arguments about a deterministic sequence; no randomness hypothesis on the sequence is used.

**3. Lemma P, lines 88–90 — PROVED**

The required grid point exists within the range of (1).

The interval
\[
[s-\rho,s-3\rho/4]
\]
has length \(\rho/4\). Its length exceeds the grid spacing \(\eta=4\kappa\rho\) when \(\kappa<1/16\); the stated restriction \(\kappa<1/32\) suffices.

From \(x_j\le S<x_{j+1}\),
\[
x_{j-1}>S-2\eta>s-\rho/2-8\kappa\rho.
\]
Thus, for \(\kappa<1/32\),
\[
x_{j-1}>s-3\rho/4\ge z.
\]
So \(z\) lies in \([s-\rho,s+\rho]\), where (1) applies, and strictly precedes the beginning of \(J\).

At this convergence point,
\[
C_{\operatorname{time}z}(d)
\ge T^{z-\kappa\rho-o(1)}
\ge T^{s-2\rho-o(1)}.
\]
The condition \(\rho<(s-b)/3\) ensures
\[
s-2\rho>b+\rho/6.
\]
Consequently this count exceeds \(T^{b+\rho/6}+K_d\) for sufficiently large \(T\). The emitter has therefore delivered every sufficiently large prime in the required range before \(J\).

For a pair, take \(b=\max(b_1,b_2)<s\). Each emitter in \(D(s)\) has delivered both selected primes before \(J\), and different emitters give distinct occurrence positions. Therefore
\[
C_n(p)\ge k(s),\qquad C_n(q)\ge k(s),
\qquad \sigma\ge2k(s).
\]

Only emitters are used here. No unjustified assumption that a composite fast source delivers every integer is present.

**4. Lemma F, lines 79–86 — PROVED**

The uses of inversion occur at one common horizon \(N=\operatorname{time}s\), which is sufficient.

If 4 is slow and \(v\in D(s)\setminus\{3\}\), then \(v\ne4\), and
\[
C_N(v)=T^{s+o(1)},\qquad U_N=T^{s+o(1)}.
\]
Thus
\[
y=\min(C_N(v),U_N)=T^{s+o(1)}.
\]
All proper divisors of \(v\) at least 3 are slow, so
\[
P_N(v)\le O(1)+T^{s-c+o(1)}.
\]
Inversion with \(r=1\) gives
\[
\pi(y)\le C_N(4)+P_N(v)+4.
\]
The left side has exponent \(s\); the right side has exponent strictly below \(s\). This is impossible.

If 4 is fast and 5 is slow, apply the same argument with
\[
y=\min(C_N(v),U_N,V_N)
\]
and \(r=2\). The candidate \(v\notin\{3,4\}\) cannot equal the slow value 5, so the source is distinct from the two delivery sources and satisfies the inversion lemma’s size requirement.

Finally, when 3, 4 and 5 are fast, an additional element of \(D(s)\) cannot be divisible by any of them: otherwise it would have a fast proper divisor.

No uniform lower bound over a neighborhood is needed for these inversion applications. Convergence at the single good point supplies all required estimates.

**5. Lemma K and the case analysis — PROVED after the singleton repair**

For the repaired singleton probability space, Lemma 7 gives a sufficiently large prime with at least \(r(s)\) visits in \(J\). The lifetime cap of five visits gives
\[
r(s)\le5.
\]

If 7 is slow, at the endpoint \(N=\operatorname{time}(x_{j+2})\),
\[
C_N(7)\le T^{s-c+o(1)}.
\]
The outputs of 7 are its visit indices plus 2. For sufficiently small \(\rho\), their maximum by this horizon is therefore smaller than the sampled prime \(p\) by a power of \(T\). Seven has not yet delivered \(p\).

The theorem of note 19 says that 7 is infinite. Since it is prime, it eventually delivers every sufficiently large integer, including this \(p\). This later occurrence is distinct from the \(r(s)\) occurrences in \(J\). Hence
\[
r(s)+1\le5,\qquad r(s)\le4.
\]

This is the only use of the previously established infinitude of 7. Elsewhere, if 7 belongs to \(D(s)\), its being fast already implies that it is infinite.

The case analysis at lines 100–111 is **CORRECT**:

| \(D(s)\) | Forced obstruction |
|---|---|
| \(\{3,4\}\) | \(7\le y\le13\); no admissible two-term run exists. |
| \(\{3,4,5\}\) | \(9\le y\le13\); every three-term run contains 11, 13 or 14. |
| \(\{3,4,5,g\}\) | Starts \(10,11,12,13\) each require \(g\) to divide two coprime uncovered integers. Start 9 forces \(g=11\). |
| \(\{3,4,5,g,h\}\) | Lemma K forces 7 into \(D(s)\). Starts 11 and 13 each require the remaining element to divide two distinct uncovered primes. Start 12 forces that element to be 13. |

The emitter upgrades are essential and valid:

- In the four-element case, \(g=11\) is a fast prime, hence an emitter. Thus \(k(s)\ge4\), giving \(y=3+\sigma\ge11\), contrary to the forced start 9.
- In the five-element case, the remaining element 13 is a fast prime. Thus \(k(s)\ge5\), giving \(y\ge13\), contrary to the forced start 12.

The first \(r(s)\) pair outputs are all within the tracked range:
\[
y+r(s)-1=2+\sigma+r(s)\le17<100.
\]
There is no circular use of Lemma 7(d).

The parameter order is valid. Fix the limit, good point and pair centers; choose \(\kappa\) small enough for positive success probability and the grid inequalities; choose \(\rho\) small enough for the density estimates, slow gaps, window separation, delivery inequalities and time-domain restrictions; finally let \(T\to\infty\) along the selected subsequence. The constants in the \(o(1)\) terms may depend on the fixed \(\kappa,\rho\). The \(O(\kappa)\) coefficient is independent of \(\rho\).

This proves Theorem S at every good point.

**6. Corollaries S1–S2, lines 119–125 — PROVED**

For a fixed tracked \(v\ge4\) not divisible by 3, Theorem S gives
\[
\delta=s-\varphi_v(s)>0.
\]
Set \(\varepsilon=\delta/(2s)\). At \(n=\operatorname{time}s\),
\[
C_n(v)\le T^{\varphi_v(s)+o(1)}
<T^{s(1-\varepsilon)}
\le U_n^{1-\varepsilon}
\]
for sufficiently large \(T\). Since \(n\ge U_n\ge T^s\), these horizons tend to infinity.

For \(v>100\), construct the finite family through
\[
M=\max(100,v).
\]
The same proof applies. Its case analysis does not depend on the upper cutoff: Lemma K still gives \(r\le5\), and the relevant outputs remain at most 17.

The quantifiers are
\[
\forall\,v\ge4,\ 3\nmid v,\quad
\exists\,\varepsilon_v>0
\quad\text{such that the inequality holds infinitely often.}
\]
A common exponent for all infinitely many \(v\) is not established.

Corollary S2 is the valid contrapositive. Here
\[
C_N(v)\ge U_N^{1-o(1)}
\]
means the lower bound holds eventually for every fixed exponent loss. It contradicts S1’s infinitely many violations with a fixed positive loss. A lower bound asserted only along an arbitrary subsequence would not suffice.

**7. Remark S3, line 129 — transfer PROVED; recurrence wording needs clarification**

The required hypotheses hold for A124056. However, the phrase “with the same statements” must not assert that the raw identity (0.1) is unchanged.

For A124056,
\[
a(t+1)=1+\sum_{d\mid a(t)}C_{t-1}(d),
\]
whereas A384336 lacks the initial \(1\). For example, at the first visit of 3 in A124056, \(t=4\),
\[
a(5)=3,\qquad \sum_{d\mid3}C_3(d)=2.
\]
Thus a literal unchanged-(0.1) reading is **WRONG**.

The needed consequences nevertheless transfer:

| Input | Verification in A124056 |
|---|---|
| Prime and distinct odd-prime-product outputs | Unchanged, because the current-term contribution compensates for the different eventual count of 1. |
| Prime lifetime cap under finiteness of 8 | Unchanged: the sixth visit outputs 8. |
| Strict increase and skipped-output bound for every source, including even composites | Adding a constant 1 preserves the increment rule. Also \(1+F_{t-1}(v)\le F_N(v)\) for \(t\le N-1\), so the complement-counting proof above applies unchanged. |
| Emitters | Proper-divisor counts stabilize, giving eventual consecutive outputs. The changed constant is harmless. |
| Delivery by 4 | Its \(j\)-th output is \(j+3\), rather than \(j+4\); the required delivery property remains valid. |
| Inversion | The output bound \(L_N(v)\subseteq[1,F_N(v)]\) survives, so the same inequality holds. |
| Fixed-value upper bounds | The same induction using inversion applies. |
| Infinitude of \(3,4,5,7\) | Available from the stated earlier results. |

This checks even composite fast sources explicitly; transferring only the odd-input formulas would not be enough.

Lemma 3 of A124056 note 09 gives the unconditional lower bound
\[
V_N\ge U_N^{1-o(1)}.
\]
Together with the fixed-value upper bound, it forces
\[
\varphi_4(s)=s
\]
in every limit. Under hypothetical finiteness of 8, the transferred, repaired proof of Theorem S forces 4 to be slow at every good point. This contradiction proves infinitude of 8.

There is no circular use of A124056’s earlier theorem that 8 is infinite. Proposition C and the previous proof’s interval layouts are unnecessary.

A suitable replacement for the transfer sentence is:

> All required output, delivery, inversion and skipped-output consequences hold in A124056, using its current-term recurrence and its different bounded contributions from 1 and 2.

**8. Numerical verification and scope**

**NUMERICAL.** I wrote and ran `independent_audit.py`. It checked all divisibility-antichain candidates through 100 allowed by Lemmas F and K: 73 sets. The only surviving set and parameters were
\[
D=\{3\},\qquad \sigma\in\{3,6,9\}.
\]

Two weakened checks confirmed the roles of the critical hypotheses:

- Removing the slow-7 bound leaves the additional case
  \[
  D=\{3,4,5,13,14\},\qquad \sigma=9.
  \]
- Omitting the emitter upgrades for additional fast primes leaves
  \[
  (\{3,4,5,11\},6),\qquad
  (\{3,4,5,7,13\},9).
  \]

I also ran the supplied checker successfully. It checks 78 sets because it retains five sets whose additional elements divide one another; these harmless extra candidates do not survive.

Direct generation from each defining recurrence through \(N=2000\) verified the prime and distinct odd-prime-product output formulas, and checked the skipped-output bound for \(3\le v\le100\) at horizons \(100,1000,2000\). All assertions passed.

**PROVED.** The analytical arguments above establish the requested conclusions after repairing line 49 and stating the A124056 recurrence correctly.

No Lean run, external write, or prior-art search was performed. No novelty claim is made. The finite computations support the case analysis and recurrence identities; they do not verify the asymptotic arguments.
