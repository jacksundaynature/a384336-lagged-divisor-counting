> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human. Its Lemmas 1–3, Corollary 4, Lemmas 5–6 and Theorem 7 (the maximal-counter return lemma and the contradiction with W_2) were checked by Claude (`ANS-042-claude-referee-of-ANS-043A.md`): correct; an independent second audit (`ANS-045-audit.md`, also by Codex) agrees. **The section on ANS-041's array, the relaxation example, the line-specific table and (18)–(19) have not been refereed.** A self-contained version of the proof is `notes/13_five_infinite.md`. Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

**CONTRADICTION OBTAINED from the refereed \(W_2\) inputs: actual successor reachability gives \(M_N\le U^{1+\rho+o(1)}\), contradicting \(M_N\ge U^{3-o(1)}\), since \(\rho<2\).**

**Executive summary**

- **PROVED HERE:** a maximal-counter return lemma combines distinct actual outputs, low-rank divisor sums, and chronological two-step allocation.
- Write \(J=\max_n C_N(n)\), \(T=\max_{n\le N}\tau(n)\), and
  \[
  H_G=\sum_{\Omega(n)\le K_N}\frac{C_N(n)}n,
  \qquad K_N=\left\lceil\frac{10\log N}{\log\log N}\right\rceil.
  \]
  The lemma gives, for every sufficiently large horizon,
  \[
  J\le 2A_N(\lceil4TH_G\rceil)+6,
  \qquad M_N\le16T^2H_GH.
  \]
- **REFEREED INPUTS:** under \(W_2\), uniform crossing has forcing \(B_N\le U^{1+o(1)}\), \(N\le U^{2\rho+o(1)}\), and \(H\le U^{\rho+o(1)}\).
- **PROVED HERE, also covered by ANS-035B:** these inputs imply \(H_G\le U^{1+o(1)}\).
- Consequently,
  \[
  M_N\le U^{1+\rho+o(1)}.
  \]
- **REFEREED INPUT:** the cubic terminal-target theorem gives \(M_N\ge U^{3-o(1)}\). These bounds contradict one another.
- Using ANS-039 instead gives the stronger maximum bound
  \[
  M_N\le U^{1+\sigma_*+o(1)},\qquad
  \sigma_*=(\rho+\gamma)/2.
  \]
- **NUMERICAL:** the two maximum exponents are \(2.728647238998\ldots\) and \(2.573246587393\ldots\).
- The argument closes the contradiction through the maximum. It does **not** claim a separately established transfer exponent below \(3/2\).
- The request’s interval-distribution inference is invalid. The repair uses an exceptional-set density smaller than \(1/T\), followed by an **averaged** successor bound.
- **NUMERICAL:** an independently generated prefix of \(100{,}001\) terms passed the finite checks below.
- **Status:** the new argument is a complete paper proof from the identified refereed inputs. It has not received independent review or Lean verification. Its conclusion is that \(5\) occurs infinitely often.

---

I chose the following line:

1. Audit the proposed interval-like output inference and formulate exact arrival accounting.
2. Replace an arbitrary heavy set by a value whose counter is maximal, so its output range is controlled by its own count.
3. Use divisor-closed low-rank averaging to allocate many of its actual two-step successors to a small-value interval.

**Definitions and input status.** Use one-based indexing and
\[
C_N(n)=\#\{t\le N:a(t)=n\},\qquad
F_N(y)=\sum_{d\mid y}C_N(d),
\]
\[
P_N(y)=F_N(y)-C_N(y),\qquad U=C_N(3),
\]
\[
H=\sum_n\frac{C_N(n)}n,\qquad
A_N(Q)=\sum_{n\le Q}C_N(n),
\]
\[
J=\max_n C_N(n),\qquad
M_N=\max_{j\le N+1}a(j).
\]
For this answer, define the convenient uniform divisor bound
\[
T=T_N:=\max_{1\le n\le N}\tau(n).
\]
This may exceed the maximum over visited sources used in earlier answers.

The defining lagged recurrence implies, for \(t\ge2\),
\[
a(t+1)=F_t(a(t))-1.                                      \tag{1}
\]
Also \(a(j)\le j-2\) for \(j\ge3\), so all relevant values are at most \(N\).

An upper bound \(X_N\le U^{b+o(1)}\) means that, for every fixed \(\eta>0\), \(X_N\le U^{b+\eta}\) at every sufficiently large horizon.

The inherited inputs are as follows.

| Input | Status and location |
|---|---|
| Inclusive recurrence (1), positive terms, strictly increasing outputs at successive visits to one source | Unconditional; re-derived below |
| Uniform crossing \(C_N(n)\le B_N+\kappa P_N(n)\), for an admissible fixed \(\kappa>1\), with \(B_N\le U^{1+o(1)}\) | Refereed: ANS-036, lines 29–54 |
| \(U\to\infty\), \(H\le U^{\rho+o(1)}\), \(N,M_N\le U^{2\rho+o(1)}\), where \(\zeta(\rho)=2\) | Refereed transfer and capacity consequences: ANS-036, lines 11–13, 51–55, 127–149 |
| Low-rank harmonic mass for every fixed cutoff \(A\log U/\log\log U\) | ANS-035B, lines 380–472; refereed in ANS-036, lines 131–133; proved again below |
| \(M_N\ge U^3(1-O(1/\log U))\) | ANS-033A, lines 151–184; refereed in ANS-034, with the input audit completed in ANS-036 |
| Optional improvement \(H\le U^{(\rho+\gamma)/2+o(1)}\) | ANS-039, lines 206–245; refereed in ANS-040, lines 10–15 |
| Finite return lemma and its application to the maximum | Proved here; not independently refereed or formalized |

The cubic theorem uses the existing prime-closure and delivery results, the rough-semiprime classification and count, and the older transfer/capacity estimates. It does not depend on the return lemma proved here. ANS-036, lines 135–149, distinguishes its reported Lean inputs from its refereed paper inputs.

**Lemma 1 — Exact arrival accounting (unconditional).** For a set \(B\) of positive integers, put
\[
I_B=\mathbf1_{a(1)\in B}+\mathbf1_{a(2)\in B}.
\]
Then
\[
C_N(B)-I_B
=
\#\{2\le t\le N-1:F_t(a(t))-1\in B\}.                    \tag{2}
\]
If
\[
c_y=\#\{2\le t\le N-1:a(t)=y\},
\]
then
\[
\boxed{
C_N(B)-I_B
\le
\sum_{y:c_y>0}
\min\!\left(c_y,\,
\#\bigl(B\cap[1,F_N(y)-1]\bigr)\right).
}                                                       \tag{3}
\]

*Proof.* Equation (2) is the change of index \(j=t+1\) in the recurrence. At successive visits to a fixed source \(y\), \(F_t(y)\) strictly increases: each additional own visit contributes one, and all other contributions are nondecreasing. Thus its actual outputs are distinct. They all lie in \([1,F_N(y)-1]\), proving (3). ∎

In particular, for \(n\ge3\),
\[
C_N(n)\le
\#\{y:c_y>0,\ F_N(y)>n\}.                               \tag{4}
\]
For \(n=1,2\), the initial-position correction must be retained.

This verifies the substance of the request. It also specifies which final counter is relevant: \(F_N(y)\), not merely \(C_N(y)\).

**The unreachable part of ANS-041’s array.** Let
\[
S_{\rm core}=\sum_{q\le U}c(q)=U^{1+\sigma_*+o(1)}
\]
in that construction. Its padding modulus is
\[
D=U^{1/120+o(1)},\qquad M=U^{3+o(1)}.
\]
For every possible visited supplier \(y\le M\),
\[
F(y)\le
S_{\rm core}
+(4D+2)\tau(y)+O(\sqrt U+1)
\le U^{1+\sigma_*+o(1)}.                                \tag{5}
\]
Therefore every padded value above the right-hand side of (5) has **no possible supplier at all**.

This excludes almost all padding mass, not just the single largest value. If \(Z=U^{1+\sigma_*+o(1)}\) bounds (5), the padding above \(Z\) has total count
\[
4D\left(\frac{M-Z}{D}+O(1)\right)
=4M-o(M).
\]
Since \(1+\sigma_*<3\), this is asymptotically the whole padding mass.

ANS-041, lines 546–566, is therefore **CORRECT with the supplier domain made explicit**. The maximum must be taken over visited suppliers, or over \(y\le M\). An unrestricted maximum over all positive integers would be inappropriate: an enormous common multiple can collect every counter without ever being visited.

**Why the proposed interval inference fails.** Strict increase does not make a source’s own outputs equidistributed.

Here is an exact local crossing relaxation. Start a source’s divisor counter at level \(1\). Before each own event, insert \(m-1\) proper-divisor events. Its successive own outputs are
\[
m,2m,\ldots,cm,
\]
while its own count is \(c\) and its inserted proper-divisor count is \((m-1)c\).

For \(m=3\), every output is divisible by \(3\). The density-\(2/3\) extraction inequality allows this:
\[
\frac23c\le \frac13(2c)+0.
\]
Taking \(m\) divisible by a large power of \(2\) also confines every output to high rank.

This is a counterexample to the inference from local counter crossings to interval statistics. It is explicitly a relaxation, not a trajectory satisfying every recurrence equation.

The repair below does not attempt to force a \(2/3\) proportion of \(3\)-free outputs.

**Lemma 2 — Divisor-closed averaging (unconditional).** Let \(G\) be divisor-closed and define
\[
H_G=\sum_{d\in G}\frac{C_N(d)}d.
\]
For every real \(X\ge1\),
\[
\boxed{
\sum_{\substack{y\le X\\y\in G}}F_N(y)\le XH_G.
}                                                       \tag{6}
\]

*Proof.* If \(y\in G\), every divisor of \(y\) lies in \(G\). Hence
\[
\begin{aligned}
\sum_{\substack{y\le X\\y\in G}}F_N(y)
&=\sum_{d\in G}C_N(d)
  \#\{y\le X:y\in G,\ d\mid y\}\\
&\le\sum_{d\in G}C_N(d)\left\lfloor\frac Xd\right\rfloor
\le XH_G.
\end{aligned}
\]
The sum over \(y\) may include unvisited integers; this only enlarges the available upper bound. ∎

This averaging statement is the essential replacement for a pointwise low-rank successor estimate. It remains useful at ranks much larger than \(O(\log\log N)\).

**Lemma 3 — Finite return inequality (unconditional).** Let
\[
b_G(X)=\#\{1\le y\le X:y\notin G\}.
\]
For every visited source \(x\), every integer \(Q\ge1\), and
\[
X_x=F_N(x)-1,
\]
one has
\[
\boxed{
C_N(x)
\le
3+b_G(X_x)+\frac{X_xH_G}{Q}+A_N(Q).
}                                                       \tag{7}
\]

*Proof.* Consider the source positions
\[
I_x=\{t:2\le t\le N-2,\ a(t)=x\}.
\]
At most three positions were omitted, so
\[
|I_x|\ge C_N(x)-3.
\]
For these positions, the first successors
\[
y_t=a(t+1)
\]
are distinct and at most \(X_x\).

Partition these first successors into three groups.

- Those outside \(G\): at most \(b_G(X_x)\).
- Those in \(G\) with \(F_N(y_t)>Q\): by (6), at most \(X_xH_G/Q\).
- Those in \(G\) with \(F_N(y_t)\le Q\): their actual second successors satisfy
  \[
  a(t+2)=F_{t+1}(y_t)-1\le F_N(y_t)-1\le Q.
  \]
  The positions \(t+2\) are distinct and lie within the first \(N\) terms. Thus there are at most \(A_N(Q)\) such events.

Adding the three bounds proves (7). ∎

**Corollary 4 — Maximal-counter return bound.** Suppose \(1\in G\), and suppose
\[
b_G(X)\le\varepsilon X\qquad(1\le X\le N),
\qquad \varepsilon T\le\frac14.
\]
Set
\[
Q=\lceil4TH_G\rceil.
\]
Then
\[
\boxed{J\le2A_N(Q)+6}                                    \tag{8}
\]
and
\[
\boxed{
M_N\le8T^2H_GH+2TH+6T\le16T^2H_GH.
}                                                       \tag{9}
\]

*Proof.* Choose \(x_*\) with \(C_N(x_*)=J\). Since every divisor counter is at most \(J\),
\[
X_{x_*}<F_N(x_*)\le\tau(x_*)J\le TJ.
\]
Therefore
\[
b_G(X_{x_*})\le J/4,
\qquad
\frac{X_{x_*}H_G}{Q}\le J/4.
\]
Substituting into (7) gives
\[
J\le3+\frac J2+A_N(Q),
\]
which is (8).

Every noninitial value through position \(N+1\) is an actual output from a source visited by horizon \(N\). Thus
\[
M_N\le TJ.                                              \tag{10}
\]
Also
\[
A_N(Q)\le QH,\qquad Q\le4TH_G+1.
\]
Combining these inequalities proves the first bound in (9). The second follows from \(T,H,H_G\ge1\). ∎

The maximal-counter choice is decisive. It makes the source’s output range at most \(TJ\), so an exceptional set of density \(o(1/T)\) cannot contain a substantial fraction of its \(J-O(1)\) distinct outputs.

**Lemma 5 — A suitable rank cutoff.** Put
\[
L_N=\frac{\log N}{\log\log N},\qquad
K_N=\lceil10L_N\rceil,\qquad
G_N=\{n:\Omega(n)\le K_N\}.
\]
Then \(G_N\) is divisor-closed, and there exists \(\varepsilon_N\) such that
\[
\#([1,X]\setminus G_N)\le\varepsilon_NX
\quad(1\le X\le N),
\qquad
T_N\varepsilon_N\longrightarrow0.                       \tag{11}
\]

*Proof of the divisor bound.* Split the prime factors of \(n\le N\) at \(\sqrt{\log N}\).

There are at most \(\sqrt{\log N}\) small primes, and each exponent is at most \(\log N/\log2\). Their contribution to \(\log\tau(n)\) is
\[
O(\sqrt{\log N}\log\log N)=o(L_N).
\]
For the larger primes,
\[
\sum_{p>\sqrt{\log N}}v_p(n)\le2L_N.
\]
Using \(a+1\le2^a\), their contribution is at most \(2(\log2)L_N\). Consequently
\[
\log T_N\le(2\log2+o(1))L_N.                             \tag{12}
\]

*Proof of the rank-tail bound.* Fix \(z=3/2\). For \(X\ge2\),
\[
\begin{aligned}
\#\{n\le X:\Omega(n)>K\}
&\le z^{-K}\sum_{n\le X}z^{\Omega(n)}\\
&\le Xz^{-K}
  \prod_{p\le X}(1-z/p)^{-1}.
\end{aligned}
\]
The logarithm of the product is
\[
z\sum_{p\le X}\frac1p+O(1)=O(\log\log(X+2)).
\]
For completeness, the sufficient prime-reciprocal estimate follows by taking \(s=1+1/\log X\):
\[
\sum_{p\le X}\frac1p
\le e\log\zeta(s)
\le e\log(1+\log X).
\]
Thus, for absolute constants \(C,c\),
\[
\varepsilon_N=Cz^{-K_N}(1+\log N)^c
\]
is an admissible uniform bound. By (12),
\[
\log(T_N\varepsilon_N)
\le
\bigl(2\log2-10\log(3/2)+o(1)\bigr)L_N
\longrightarrow-\infty.
\]
This proves (11). ∎

Only a subpower density saving is needed here: it competes with the subpower divisor factor \(T\), rather than with a fixed power of \(U\).

**Lemma 6 — The required low-rank harmonic mass under \(W_2\).**
For the cutoff in Lemma 5,
\[
\boxed{H_{G_N}\le U^{1+o(1)}.}                           \tag{13}
\]

*Proof.* Fix one admissible constant \(\kappa>1\), put \(q=1+\kappa\), and use the refereed crossing estimate
\[
C_N(n)\le B_N+\kappa\sum_{\substack{d\mid n\\d<n}}C_N(d),
\qquad B_N\le U^{1+o(1)}.
\]
Enlarge \(B_N\) to cover the initial values.

Write
\[
m(n)=\frac{\Omega(n)!}{\prod_pv_p(n)!}.
\]
Divisor induction gives
\[
C_N(n)\le B_Nq^{\Omega(n)}m(n).                          \tag{14}
\]
Here is a direct justification. If \(\Omega(n)=r\), then for every \(j\le r\),
\[
\sum_{\substack{d\mid n\\\Omega(d)=j}}m(d)\le m(n).
\]
Indeed, each prime word of length \(j\) dividing \(n\) can be extended by appending the remaining primes in increasing order; this injects it into the prime words for \(n\). Therefore the inductive bound gives
\[
\begin{aligned}
C_N(n)
&\le B_N+\kappa B_Nm(n)\sum_{j=0}^{r-1}q^j\\
&=B_N+B_Nm(n)(q^r-1)
\le B_Nm(n)q^r.
\end{aligned}
\]

Let \(S_N=\sum_{p\le N}1/p=O(\log\log N)\). Prime-word enumeration now yields
\[
\begin{aligned}
H_{G_N}
&\le B_N\sum_{r=0}^{K_N}q^r
       \sum_{\substack{n\le N\\\Omega(n)=r}}\frac{m(n)}n\\
&\le B_N\sum_{r=0}^{K_N}(qS_N)^r.
\end{aligned}
\]
The logarithm of the final factor is
\[
O(\log(K_N+1))+O(K_N\log\log\log N)=o(\log N).
\]
The inherited polynomial relation \(N\le U^{2\rho+o(1)}\) converts this to \(o(\log U)\), proving (13). ∎

This also lies within the previously refereed fixed-\(A\) theorem. Since \(\rho<2\), eventually \(U\le N\le U^4\), and hence
\[
K_N\le50\frac{\log U}{\log\log U}
\]
for all sufficiently large horizons. No growing choice of the constant \(A\) is being smuggled into ANS-035B.

**Theorem 7 — The contradiction.** Under the refereed \(W_2\) inputs,
\[
\boxed{M_N\le U^{1+\rho+o(1)}.}                         \tag{15}
\]

*Proof.* Lemma 5 makes Corollary 4 applicable at every sufficiently large horizon. Lemma 6 and \(T=U^{o(1)}\) give
\[
M_N\le16T^2H_{G_N}H
\le U^{1+o(1)}H.
\]
Using the older refereed transfer \(H\le U^{\rho+o(1)}\) proves (15). ∎

The cubic terminal-target theorem gives
\[
M_N\ge U^{3-o(1)}.                                      \tag{16}
\]
Its relevant mechanism is that all but \(o(U)\) occurrences of \(3\) have fresh rank-three predecessors, and a predecessor created at clock \(u\) exceeds \((u+2)^3\). The last such event completed by \(N\) has \(u=(1-o(1))U\), yielding (16).

Combining (15) and (16),
\[
U^{3-o(1)}\le U^{1+\rho+o(1)}.
\]
This is impossible as \(U\to\infty\), because \(\rho<2\). No decimal approximation is needed: \(\zeta\) is strictly decreasing on \((1,\infty)\), and
\[
\zeta(2)
<
1+\sum_{n=2}^{\infty}\frac1{n(n-1)}
=2.
\]
Thus the solution of \(\zeta(\rho)=2\) lies below \(2\).

Therefore \(W_2\), the assertion that \(5\) occurs only finitely often, is false.

The stronger ANS-039 transfer optionally sharpens (15) to
\[
\boxed{
M_N\le U^{1+(\rho+\gamma)/2+o(1)}.
}                                                       \tag{17}
\]
Equivalently, the cubic bound and the new return lemma force
\[
H\ge U^{2-o(1)},
\]
already contradicting the older upper exponent \(\rho<2\).

**Line-specific assessment of the proposed route.**

| Passage | Verdict | Reason or repair |
|---|---|---|
| the request: arrival accounting and distinct suppliers | **CORRECT with endpoints** | Equations (2)–(4) give the exact form; initial values need their correction. |
| Lines 28–31: heavy values emit values larger than their count | **GAP when the final count is used for every visit** | At the \(j\)-th visit the output is at least \(j-1\); a large final count does not make early outputs large. A positive fraction of the last visits does give a corresponding lower scale. |
| Lines 34–36: outputs have interval rank/divisibility statistics | **WRONG as an inference from monotonicity** | The local history with outputs \(3,6,\ldots,3c\) is a counterexample. Proper-divisor events can consume all selected levels. |
| Lines 40–41: almost all time lies on heavy high-rank values | **GAP** | ANS-035B concentrates harmonic mass, and ANS-037 concentrates a weighted moment. Neither statement alone concentrates the unweighted number of visits. |
| Line 43: a positive fraction returning below \(U^{1+o(1)}\) gives “no gain” | **WRONG arithmetic conclusion** | Such a fraction would imply \(N\le U^{1+\sigma_*+o(1)}\), which already contradicts \(N\ge U^{3-o(1)}\), since \(\sigma_*<2\). Establishing that fraction is the missing premise. |
| Lines 45–51: all values below \(U^{1/2}\) are covered by the low-rank harmonic estimate | **GAP, correctly anticipated in the request** | Powers such as \(2^j\) escape the fixed-\(A\) cutoff. Small numerical value does not imply the required rank bound. |
| Line 53: repair at the next level of reachability | **RESOLVED HERE** | Corollary 4 establishes a positive return fraction for a maximal counter. Actual maximum reachability then suffices; no positive fraction of all \(N\) positions is needed. |

For clarity, the available small-value estimates are already stronger than needed **if** a positive fraction of all positions could be forced there. For fixed \(\gamma<s<\rho\), ANS-039 gives
\[
D_s\le U^{1+(\rho-s)/2+o(1)}.
\]
Consequently, for \(Q\le U^{1/2+o(1)}\),
\[
A_N(Q)\le Q^sD_s
\le U^{1+\rho/2+o(1)},                                  \tag{18}
\]
and
\[
\sum_{n\le Q}\frac{C_N(n)}n
\le Q^{s-1}D_s
\le U^{(1+\rho)/2+o(1)}.                                \tag{19}
\]
The latter is not the proposed \(U^{1+o(1)}\) estimate. Nevertheless, (18) would contradict a positive-fraction return from \(N\ge U^{3-o(1)}\).

The proof above avoids that unresolved global fraction entirely.

**Numerical verification.** The independent program `audit.py` generated terms from the original lagged eligible-history definition. Its results are in `audit_results.json`.

The run generated \(100{,}001\) terms and completed:

| Check | Number |
|---|---:|
| Comparisons with literal history counting, through term \(2{,}000\) | 1,998 |
| Inclusive recurrence identities | 99,999 |
| Strict output increase at repeated visits to a source | 94,839 |
| Source-row edge injectivity | 7,342 |
| Exact set-arrival identities and capacities | 30 |
| Exact divisor-closed averaging inequalities | 1,949,600 |
| Finite return inequalities (7) | 228,576 |
| Maximal-counter corollary checks | 5 |
| Actual two-step position injections | 40 |
| Local skipping counterexamples | 9 |

Maximum reachability was also checked at all five horizons \(100,1000,5000,20000,100000\). Inequality checks used integers or exact rational arithmetic.

Selected measurements:

| \(N\) | \(U\) | \(V\) | \(M_N\) | \(J\) | \(H\) |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 247 | 33 | 68.135932 |
| 5,000 | 97 | 78 | 846 | 97 | 200.064290 |
| 20,000 | 233 | 187 | 2,703 | 233 | 495.004677 |
| 100,000 | 669 | 548 | 9,715 | 669 | 1,481.308206 |

These are unconditional finite checks. They do not test an eventual \(W_2\) regime, and the finite corollary’s numerical bounds are loose.

The zeta roots were recomputed at 45-digit working precision:
\[
\rho=1.72864723899818361813510301029769\ldots,
\]
\[
\gamma=1.41784593578735729296211253831904\ldots.
\]
Their decimals are numerical; the contradiction uses only exact inequalities and the cited inputs.

A separate summary check initially contained a hand-entered total larger by one. Reaggregation gave \(2{,}382{,}443\) counted checks; no mathematical audit assertion failed.

**Search and execution record.** Prior-work searches on 2026-12-06 covered `A384336`, arXiv, `the-omega-institute/trureturing`, and Left to Solve pull-request URLs. Additional searches used “lagged divisor sequence” and `oeis-a384336`. JST clock readings during the work included **12:15:57**, **12:18:06**, and **12:19:18**, obtained with the prescribed date command.

The [OEIS entry](https://oeis.org/A384336) supplies the defining recurrence and describes the full infinite-recurrence assertion as conjectural. The inspected [merged Left to Solve reduction #154358](https://github.com/lefttosolve2/open-math-agents/pull/154358) retains two hypotheses; it does not establish the maximal-counter return lemma above. The arXiv and trureturing searches returned no relevant sequence-specific proof. These were limited searches, not an exhaustive novelty determination.

