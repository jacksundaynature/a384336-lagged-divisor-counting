> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human, in parallel with ANS-043A on a different route. It has **not** been refereed. It is published as context. Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

**UNRESOLVED: I do not obtain a contradiction to \(W_2\), or an improvement on the upper exponent \(1/3\).**

- **PROVED from the refereed inputs:** the last cubic terminal event supplies a proper divisor \(d\) with
  \[
  C_N(d)\ge U^{3-o(1)},
  \]
  stronger than the \(U^{2.86-o(1)}\) suggested in the request.
- **WRONG as an inference:** \(P(d)\ge2C(d)\) does not imply that a proper divisor is heavier. A finite counter-array example has \(C(d)=27\), \(P(d)=54\), and all proper-divisor counters at most \(24\).
- **GAP:** \(P(d)<2C(d)\) does not imply \(r(d)\ge cC(d)\) for a fixed \(c>0\). A fixed proportional gap below \(2C(d)\) is required.
- **PROVED about a relaxation:** even with \(\tau(d)=O(\log d)\), repeated divisor descent can lose a fixed power. Thus the losses cannot simply be absorbed into \(U^{o(1)}\).
- **CORRECT:** the single-source extraction inequality, its uniform \(U^{1/2+o(1)}\) second-successor bound, and the capacity
  \[
  \sum_d r_N(d)\le U^{2.073246587\ldots+o(1)}
  \]
  all survive the audit.
- **Cumulative route:** the exact accounting retains reuse multiplicities. Monotonicity and interval occupancy alone permit \(H\) cubic terminal demands within \(O(H^3)\) time.
- **NUMERICAL:** an independently generated \(100{,}001\)-term prefix passed the unconditional checks listed below. These computations do not test \(W_2\).
- The surviving conditional window remains
  \[
  N^{1/(\rho+\gamma)-o(1)}
  \le U_N\le (N/2)^{1/3}(1+o(1)),
  \qquad
  \zeta(\rho)=2,\quad \zeta(\gamma)=3.
  \]

**1. Chosen route and conventions**

1. I first audited the proposed heavy-divisor descent, because its conclusion would immediately contradict the existing extraction capacity.
2. After identifying two failures in that descent, I derived a valid weighted replacement and an explicit relaxation exhibiting accumulated loss.
3. I then switched to cumulative terminal-event accounting, retaining the exact chronological reuse multiplicities.

Assume \(W_2\), meaning that \(5\) occurs only finitely often, except where a statement is explicitly unconditional or concerns a relaxation. Write
\[
C_N(n)=\#\{j\le N:a(j)=n\},\qquad
P_N(n)=\sum_{\substack{d\mid n\\d<n}}C_N(d),\qquad
F_N(n)=P_N(n)+C_N(n),
\]
\[
U=C_N(3),\quad V=C_N(4),\quad
\mathcal H_N=\sum_n\frac{C_N(n)}n,\quad
A_N(Q)=\sum_{n\le Q}C_N(n),
\]
and
\[
M_N=\max_{j\le N+1}a(j).
\]
I reserve \(H\) for a dyadic clock scale, avoiding confusion with the harmonic sum.

Set
\[
\sigma=\frac{\rho+\gamma}{2},\qquad \alpha=2\sigma.
\]
The exact definitions are the root equations above. Numerically,
\[
\sigma=1.573246587392770\ldots,\qquad
\alpha=3.146493174785541\ldots.
\]

An estimate \(X_N\le U^{b+o(1)}\) means that, for every fixed \(\varepsilon>0\), \(X_N\le U^{b+\varepsilon}\) at every sufficiently large horizon. Constants and thresholds may depend on the hypothetical \(W_2\) trajectory and fixed parameters, but not on a growing source or divisor.

The inputs used are:

| Input | Status and location |
|---|---|
| \(a(t+1)=F_t(a(t))-1\), \(t\ge2\); source outputs are strictly increasing | Unconditional; also checked independently below |
| \(2a(t+1)\le t+\tau(a(t))^2\), and interval occupancy | Complete proof in ANS-025A, lines 284–326; formalization reported in subsequent referee reports |
| Uniform nonemitter inversion \(C_N(y)\ll(P_N(y)+1)\log(P_N(y)+2)\) | Refereed, ANS-036, lines 36–42; underlying prime inputs reported formalized |
| \(V\ll\sqrt U\) | Refereed, ANS-036, lines 84–91 |
| Almost all terminal events have fresh rank-three targets; the last such event has clock \(u=U-O(U/\log U)\) | ANS-033A, lines 91–184; refereed in ANS-034 and ANS-036 |
| \(\mathcal H_N\le U^{\sigma+o(1)}\), \(N,M_N\le U^{\alpha+o(1)}\) | ANS-039, lines 206–245; refereed in ANS-040, lines 42–54 |
| Pointwise \(3\)-free extraction and its two-step capacity | ANS-039, lines 88–199; refereed in ANS-040, lines 23–40; re-derived below |


**2. The heavy divisor is stronger than proposed**

**Proposition 1 — PROVED under \(W_2\).** At every sufficiently large horizon \(N\), there is a proper divisor \(d\) of the supplier of the last completed rank-three terminal event such that
\[
C_N(d)\ge U^{3-o(1)}
\tag{1}
\]
and
\[
U^{3-\sigma-o(1)}
\le d\le
U^{3\sigma-3+o(1)}.
\tag{2}
\]
Numerically, the interval in (2) is
\[
U^{1.4267534126\ldots-o(1)}
\le d\le
U^{1.7197397622\ldots+o(1)}.
\]

*Proof.* Let the terminal event be
\[
a(t)=y,\qquad a(t+1)=x,\qquad a(t+2)=3,
\]
and put \(u=U_t\). The retained terminal-event theorem gives
\[
u=U-O(U/\log U),\qquad x>(u+2)^3.
\]
The recurrence gives
\[
F_t(y)=x+1.
\tag{3}
\]

Pigeonholing (3) already gives some divisor with counter at least
\[
\frac{x+1}{\tau(y)}=U^{3-o(1)}.
\]
Here \(y\le M_N\le U^{\alpha+o(1)}\), so the standard uniform divisor bound gives \(\tau(y)=U^{o(1)}\).

To ensure that the divisor is proper, observe that \(y\notin\{3,4\}\) eventually: those sources have outputs \(u+2\) and \(V_t+4\), respectively, which are too small. Nonemitter inversion therefore gives, with a uniform constant \(K\),
\[
F_t(y)
\le (P_t(y)+1)\bigl(1+K\log(t+2)\bigr).
\]
Since \(t\le N\le U^{\alpha+o(1)}\), (3) implies
\[
P_t(y)\ge U^{3-o(1)}.
\]
Pigeonholing the proper-divisor sum proves (1), also at the later horizon \(N\).

For completeness, the pointwise incoming-capacity estimate used next is
\[
nC_N(n)\le M_N\mathcal H_N
\qquad(n\ge3).
\tag{4}
\]
Indeed, the predecessors of the occurrences of \(n\) are distinct as values, by source-output injectivity. Each predecessor \(z\) satisfies \(F_N(z)>n\). Consequently,
\[
nC_N(n)
\le \sum_{z\le M_N}F_N(z)
=\sum_e C_N(e)\left\lfloor\frac{M_N}{e}\right\rfloor
\le M_N\mathcal H_N.
\]
This also re-derives the argument in ANS-021A, lines 267–281.

Now
\[
\frac{C_N(d)}d\le\mathcal H_N
\]
and (1) give the lower bound in (2). Equation (4) gives
\[
d\le\frac{M_N\mathcal H_N}{C_N(d)}
\le U^{\alpha+\sigma-3+o(1)}
=U^{3\sigma-3+o(1)}.
\]
This proves the proposition. \(\square\)

Thus the heavy-divisor pigeonhole is not the obstruction. The request’s \(N^{0.953-o(1)}=U^{2.86}\) is not an equality of scales; working directly with \(x>u^3\) gives the stronger and cleaner (1).

There are two additional qualifications to the opening setup:

- Rank three means three prime factors **with multiplicity**. Without another argument, write \(p\le q\le r\), rather than \(p<q<r\).
- From \(x=u^{3+a}\) and all prime factors exceeding \(u\), one gets
  \[
  p,q,r\le u^{1+a},
  \]
  not that all three have size approximately \(u^{1+a/3}\). The latter is a balanced-factor scenario, not a consequence of the product bound.

Neither qualification affects Proposition 1.

**3. The extraction lemma is valid; the proposed descent is not**

Choose \(K_N=O(\log\log N)\) so that
\[
G_N=\{m:3\nmid m,\ \Omega(m)\le K_N\}
\]
satisfies, uniformly over the relevant initial intervals,
\[
\#(G_N\cap[1,z])\ge\delta_Nz-B,
\qquad
\delta_N=\frac23-\varepsilon_N,\qquad \varepsilon_N\to0,
\tag{5}
\]
with an absolute endpoint allowance \(B\).

Let \(r_N(n)\) count source positions \(t\), after a fixed initial segment and with \(t\le N-1\), such that
\[
a(t)=n,\qquad a(t+1)\in G_N.
\]

**Lemma 2 — CORRECT, with a uniform endpoint error.**
\[
\delta_N C_N(n)
\le(1-\delta_N)P_N(n)+r_N(n)+O(1).
\tag{6}
\]

*Proof.* Apart from a bounded number of endpoint events, the \(C_N(n)\) outputs of source \(n\) are distinct positive integers at most \(F_N(n)-1\). By (5), at most
\[
(1-\delta_N)F_N(n)+O(1)
\]
of these outputs can lie outside \(G_N\). Therefore
\[
C_N(n)\le(1-\delta_N)(P_N(n)+C_N(n))+r_N(n)+O(1),
\]
which rearranges to (6). The omitted initial segment and final source position give an error independent of \(n\). \(\square\)

**Lemma 3 — CORRECT under \(W_2\).**
For some \(Q_N\le U^{1/2+o(1)}\),
\[
\sum_n r_N(n)\le A_{N+1}(Q_N)
\le U^{\sigma+1/2+o(1)}.
\tag{7}
\]

*Proof.* The class \(3\nmid m\) is divisor-closed. Its only unfrozen emitter is \(4\), whose counter is \(V\). Nonemitter inversion and divisor-chain expansion imply, uniformly for \(\Omega(m)\le K_N\),
\[
F_N(m)
\le (V+1)
\exp\!\left(
O(K_N\log\log N+K_N\log(K_N+2))
\right).
\]
The exponential factor is \(N^{o(1)}\). Since \(V\ll\sqrt U\) and \(N\le U^{O(1)}\),
\[
F_N(m)\le U^{1/2+o(1)}.
\]

For every event counted by \(r_N(n)\), the second successor \(a(t+2)\) is consequently at most \(Q_N\). These second-successor positions are distinct and lie by \(N+1\), proving the first inequality in (7). Finally,
\[
A_{N+1}(Q_N)
\le Q_N\mathcal H_{N+1}
\le U^{\sigma+1/2+o(1)}.
\]
Changing the horizon from \(N\) to \(N+1\) changes the harmonic sum by at most one and the clock by at most one. \(\square\)

The upper exponent in (7) is
\[
\sigma+\frac12=2.073246587392770\ldots.
\]

The proposed contradiction therefore would follow if one could find a source retaining sufficiently much of the heavy counter and having a fixed proportional extraction rate. The two asserted reasons for finding that source are invalid.

**3.1 First failure: a large sum does not supply a larger summand**

the request, says:

> “either \(P(d)\ge2C(d)\) (then a proper divisor of \(d\) is even heavier: descend …)”

**WRONG as an inference from the displayed inequality.** What follows is only
\[
\max_{\substack{e\mid d\\e<d}}C_N(e)
\ge \frac{2C_N(d)}{\tau(d)-1}.
\tag{8}
\]
The right side can be smaller than \(C_N(d)\).

A one-step loss of \(U^{o(1)}\) is harmless. A growing number of such losses requires a separate bound on their product. Strict divisor descent can have \(O(\log U)\) steps, and neither \(\tau(d)=U^{o(1)}\) nor termination alone controls that product by \(U^{o(1)}\).

**3.2 Second failure: strict inequality is not a fixed proportional gap**

the request, says:

> “\(P(d^*)<2C(d^*)\), i.e. \(r(d^*)\ge cC(d^*)\)”

**GAP.** Even with the ideal density \(\delta=2/3\), (6) gives only
\[
r\ge\frac{2C-P}{3}-O(1).
\tag{9}
\]
For example, \(P=2C-1\) permits bounded \(r\), however large \(C\) is.

A valid replacement is: for a fixed \(\eta\in(0,2)\), require
\[
P_N(e)\le(2-\eta)C_N(e).
\tag{10}
\]
Then (6) gives
\[
r_N(e)
\ge
\left(\frac{\eta}{3}-(3-\eta)\varepsilon_N\right)C_N(e)-O(1).
\]
Thus, when \(C_N(e)\to\infty\),
\[
r_N(e)\ge \frac{\eta}{12}C_N(e)
\tag{11}
\]
at every sufficiently large horizon.

Combining (7) and (11) yields the following precise sufficient target:

> **PROVED conditional criterion.** For fixed \(\eta,\xi>0\), the existence at arbitrarily large horizons of a source \(e\) satisfying
> \[
> P_N(e)\le(2-\eta)C_N(e),
> \qquad
> C_N(e)\ge U^{\sigma+1/2+\xi}
> \]
> would contradict \(W_2\).

Starting from (1), a descent loss strictly smaller than
\[
3-\left(\sigma+\frac12\right)
=\frac52-\sigma
=0.9267534126\ldots
\]
in the exponent would suffice. No such loss estimate is established here.

**4. Explicit descent relaxation and a valid weighted repair**

**4.1 A relaxation with polynomial accumulated loss**

**PROVED about counter arrays, not sequence trajectories.**

Fix \(k\ge3\), and put
\[
d_j=12\cdot2^j\qquad(0\le j\le k).
\]
Set all counters outside this chain to zero, and define
\[
C(d_0)=3\cdot2^k,
\qquad
C(d_j)=2^{k-j}3^j\quad(1\le j\le k).
\tag{12}
\]
Set
\[
r(d_0)=2^{k+1},\qquad r(d_j)=0\quad(j\ge1).
\]

For every \(j\ge1\), direct summation gives
\[
P(d_j)=\sum_{i<j}C(d_i)=2C(d_j).
\tag{13}
\]
Consequently, every source satisfies the ideal pointwise extraction inequality
\[
2C(d)\le P(d)+3r(d).
\tag{14}
\]
It also satisfies its weaker version with \(\delta_N<2/3\).

For \(k=3\), the nonzero counters are
\[
\begin{array}{c|rrrr}
d&12&24&48&96\\ \hline
C(d)&24&12&18&27.
\end{array}
\]
At \(d=96\),
\[
P(96)=54=2C(96),
\]
but every proper-divisor counter is smaller than \(27\).

Moreover,
\[
\tau(d_k)=2(k+3),\qquad C(d_k)=3^k.
\]
Every nonbase source has \(P=2C\), so descent to a source with \(P<2C\) must end at \(d_0\), where
\[
\frac{C(d_0)}{C(d_k)}
=3\left(\frac23\right)^k.
\tag{15}
\]
Writing \(X=2^k\), this ratio is
\[
3X^{-\log_2(3/2)}.
\]
It is a fixed-power loss despite \(\tau(d_k)=O(\log X)\).

This construction refutes the exponent-preserving descent inference. It does **not** satisfy all \(W_2\) inputs, fixed-value counter constraints, extraction capacities, or recurrence chronology. It is not a counterexample to a stronger descent theorem using those additional conditions.

**4.2 A weighted descent that is valid**

There is a rigorous replacement, but its guaranteed exponent is too small.

Fix \(s>\gamma\). Among divisors \(e\mid d\), choose one maximizing
\[
\frac{C_N(e)}{e^s}.
\]
For every proper divisor \(f\mid e\),
\[
C_N(f)\le C_N(e)(f/e)^s.
\]
Hence
\[
P_N(e)
\le C_N(e)
\sum_{\substack{m\mid e\\m\ge2}}m^{-s}
\le(\zeta(s)-1)C_N(e).
\]
Using (6),
\[
r_N(e)
\ge\left[1-(1-\delta_N)\zeta(s)\right]C_N(e)-O(1).
\tag{16}
\]
Because \(s>\gamma\), the bracket tends to
\[
1-\frac{\zeta(s)}3>0.
\]
Thus this weighted choice does guarantee a positive proportional extraction rate.

However, the guaranteed counter size is only
\[
C_N(e)\ge C_N(d)(e/d)^s
\ge \frac{C_N(d)}{d^s}.
\]
Applying Proposition 1 gives
\[
C_N(e)\ge
U^{\,3-s(3\sigma-3)-o(1)}.
\tag{17}
\]
Taking fixed \(s\downarrow\gamma\), the limiting guaranteed exponent is numerically
\[
3-\gamma(3\sigma-3)
=0.5616739676\ldots.
\]
This is far below the capacity exponent \(2.073246587\ldots\).

Equation (17) is a valid repair, not an optimality theorem. It shows precisely how an elementary weighted descent avoids the invalid “heavier divisor” step while losing too much for this contradiction.

**5. Occupancy near equality does not give the proposed global parity structure**

The request correctly observes that a fixed exponent gap from \(1/3\) does not force occupancy close to \(1/2\). There are two further qualifications.

First, even exponent equality does not suffice. The scalar scales
\[
x\asymp u^3,\qquad t\asymp u^3\log u
\]
have \(u=t^{1/3+o(1)}\), but \(x/t\to0\). A genuine near-equality hypothesis must control the ratio \(2x/t\), not just its exponent.

Second, suppose two divisor-membership words really do have density \(1/2-o(1)\), with only \(o(t)\) adjacent internal pairs. Each word then alternates except at \(o(t)\) adjacent positions. That does not force the two words to nearly coincide or be complementary.

**PROVED binary-word relaxation.** For length \(4m\), let
\[
A=(10)^{2m},
\qquad
B=(10)^m(01)^m.
\]
Both words have exactly \(2m\) ones and no adjacent \(11\). Nevertheless,
\[
|\{j:A_j=B_j=1\}|=m,
\]
and
\[
|\{j:A_j\ne B_j\}|=2m.
\]
Thus the two membership sets agree in phase on one macroscopic interval and disagree on another. One phase change suffices.

Accordingly, the suggested implication in the request—near coincidence or complementarity from near-tight occupancy—is **WRONG at the binary occupancy level**. Additional arithmetic or chronological information would be needed to rule out phase changes for actual divisor sets.

**6. Switching to cumulative terminal-event accounting**

Consider the rank-three terminal events with clocks
\[
H\le u_i<2H.
\]
Let \(T\) be the position of the occurrence of \(3\) that brings the clock to \(2H\). The inherited terminal-event count gives
\[
|\mathcal E|=(1-o(1))H,\qquad x_i>H^3,
\qquad T\le H^{\alpha+o(1)}.
\tag{18}
\]

**6.1 Exact chronological incidence identity**

For each event, let \(t_i\) be its supplier position and \(y_i=a(t_i)\). Then
\[
x_i+1=F_{t_i}(y_i).
\]
Summing and exchanging finite sums gives the unconditional identity
\[
\boxed{
\sum_{i\in\mathcal E}(x_i+1)
=
\sum_{j\le T}
\#\{i\in\mathcal E:j\le t_i,\ a(j)\mid y_i\}.
}
\tag{19}
\]
The right side counts each earlier position with its chronological reuse multiplicity.

Equivalently, if
\[
m_{\mathcal E}(d)=\#\{i\in\mathcal E:d\mid y_i\},
\]
then
\[
\sum_{i\in\mathcal E}(x_i+1)
\le\sum_d m_{\mathcal E}(d)C_T(d).
\tag{20}
\]

By (18), the left side is at least \(H^{4-o(1)}\). The trivial bound \(m_{\mathcal E}(d)\le|\mathcal E|\) gives only
\[
T\ge H^{3-o(1)}.
\]
Replacing the right side of (20) by \(T\) would discard the essential multiplicities.

This is the same obstruction identified in ANS-033A, lines 442–473, now with the improved upper exponent \(\alpha\).

**6.2 Updated concentration of heavy supporting divisors**

**PROVED under \(W_2\).** Assign to every sufficiently late event in \(\mathcal E\) a proper divisor \(d_i\) as in Proposition 1. Uniformly,
\[
C_{t_i}(d_i)\ge H^{3-o(1)}.
\]
If \(S_H\) is the set of assigned divisors, monotonicity of counters gives
\[
|S_H|H^{3-o(1)}
\le\sum_{d\in S_H}C_T(d)
\le T
\le H^{\alpha+o(1)}.
\]
Therefore
\[
\boxed{|S_H|\le H^{\alpha-3+o(1)}.}
\tag{21}
\]
Some assigned proper divisor supports at least
\[
\boxed{H^{4-\alpha-o(1)}}
\tag{22}
\]
terminal events.

Numerically, these exponents are
\[
\alpha-3=0.1464931748\ldots,\qquad
4-\alpha=0.8535068252\ldots.
\]

This strengthens the concentration conclusion of ANS-033A, Theorem 8. It does not make the shared counter a separate expenditure at every assigned event.

**6.3 Interval increments telescope for each supplier**

If one supplier produces \(x_1<\cdots<x_k\) at times \(t_1<\cdots<t_k\), then
\[
F_{t_{j+1}}(y)-F_{t_j}(y)=x_{j+1}-x_j.
\]
Interval occupancy gives
\[
2(x_{j+1}-x_j)
\le t_{j+1}-t_j+\tau(y)^2+1.
\]
Summing,
\[
2(x_k-x_1)
\le t_k-t_1+(k-1)(\tau(y)^2+1).
\tag{23}
\]
The charged quantity is the output range, not the sum of the outputs. Intervals belonging to different suppliers may also overlap.

**6.4 A temporal relaxation with \(H\) demands in cubic time**

**PROVED for the stated scalar relaxation.**

For sufficiently large \(H\), there are more than \(H\) distinct products with one prime factor in each interval
\[
(4H,5H),\qquad(5H,6H),\qquad(6H,7H).
\]
This follows from the prime number theorem. Choose \(H\) such products in increasing order,
\[
x_1<\cdots<x_H.
\]
Set
\[
u_i=H+i-1,\qquad t_i=2x_i,
\]
and assign all outputs to one supplier label.

Then:

- Every factor exceeds \(u_i+2\).
- Every \(x_i\) is a distinct squarefree rank-three integer of size \(\Theta(H^3)\).
- The outputs increase.
- Initial occupancy is satisfied with \(2x_i=t_i\).
- Every increment satisfies
  \[
  2(x_j-x_i)=t_j-t_i.
  \]
- The final time is \(O(H^3)\), whereas
  \[
  \sum_i x_i=\Theta(H^4).
  \]

This relaxation imposes roughness, distinct terminal targets, monotone outputs, and scalar initial and interval occupancy. It does not construct intervening sequence terms or enforce the full extraction system. Its purpose is to show that these particular cumulative constraints do not yield an exponent above \(3\).

A successful cumulative argument needs a further restriction on reuse. For example, an estimate of the form
\[
\sum_{j\le T}
\#\{i:j\le t_i,\ a(j)\mid y_i\}
\le H^{b+o(1)}T,
\qquad b<4-\alpha,
\tag{24}
\]
would contradict (18)–(19). No such estimate is proved here.

**7. Line-specific assessment of the request**

| Passage | Verdict | Finding or repair |
|---|---|---|
| Lines 9–10: existing exponent window and contradiction threshold | **CORRECT** | Use the exact exponent \(\alpha=\rho+\gamma\); the displayed decimals are approximations |
| Lines 14–17: rough rank-three terminal values | **CORRECT with qualification** | Prime factors may repeat; strict ordering needs an additional squarefreeness argument |
| Line 19: all factors approximately \(u^{1+a/3}\) | **GAP if used generally** | This is a balanced-factor case, not a consequence of their product |
| Lines 19–25: increasing outputs and interval charging | **CORRECT** | Include the harmless \(+1\) endpoint term; charges telescope to the output range |
| Lines 28–30: near-tight occupancy implies few local alternation defects | **CORRECT under actual ratio near-equality** | Exponent equality alone is insufficient |
| Lines 31–32: two tight sets nearly coincide or are complementary | **WRONG as an occupancy-only inference** | The binary-word construction in §5 has intersection density \(1/4\) |
| Lines 40–43: heavy divisor and size restrictions | **CORRECT after repairing scale conversion** | Proposition 1 gives \(C(d)\ge U^{3-o(1)}\) and the sharper interval (2) |
| Line 44: distinct outputs and their upper range | **CORRECT with endpoint/horizon qualification** | Actual outputs are at most \(M_N\). At the supplier horizon, \(d\mid y\) gives \(F_t(d)\le F_t(y)=x+1\le M_N+1\) |
| Lines 45–46: \(P(d)\ge2C(d)\) supplies a heavier proper divisor | **WRONG as an inference** | Only (8) follows; (12)–(15) exhibit accumulated polynomial loss |
| Lines 46–47: \(P(d^*)<2C(d^*)\) gives fixed proportional extraction | **GAP** | Require \(P(d^*)\le(2-\eta)C(d^*)\) for a fixed \(\eta>0\) |
| Lines 48–49: extracted outputs force small-value visits exceeding capacity | **CORRECT conditional on enough extraction** | The horizon is \(N+1\); capacity is \(U^{\sigma+1/2+o(1)}\) |
| Lines 50–52: termination makes descent losses subpower | **GAP** | A growing product of subpower losses need not be subpower |
| Line 54: cumulative fallback | **No contradiction obtained** | The exact formula (19) retains reuse; (21)–(22) quantify its concentration |

The relaxations above isolate invalid implications. They do not establish consistency of the complete inherited \(W_2\) constraint system.

**8. Numerical verification and execution record**

The independent program is `audit.py`, with output `audit_results.json`.

The sequence was generated directly from the lagged eligible-history definition. A separate literal-history calculation checked the first \(2{,}000\) terms. The completed run reported:

| Check | Range or count |
|---|---:|
| Generated sequence terms | \(100{,}001\) |
| Literal-history comparisons | \(1{,}998\) |
| Inclusive recurrence checks | \(99{,}999\) |
| Strict source-output monotonicity and pair injectivity | \(99{,}999\) |
| Occupancy inequality | \(99{,}999\) |
| Exact finite pointwise extraction inequalities | \(40{,}533\) |
| Two-step extraction capacities | \(12\) |
| Interval increment and occupancy checks | \(1{,}500\) |
| Exact chronological cumulative identity | One event family through horizon \(5{,}000\) |
| Chain-relaxation extraction checks | \(257\) |
| Strict-threshold examples | \(4\) |
| Binary parity examples | \(5\) |

The finite extraction tests used rank cutoffs \(2,3,5\), at horizons \(1{,}000\), \(5{,}000\), \(20{,}000\), and \(100{,}000\). They checked the exact count of good output levels; they did not substitute an asymptotic density into finite data.

Selected unconditional measurements were:

| \(N\) | \(U\) | \(V\) | \(M_N\) | \(\mathcal H_N\) |
|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 247 | 68.135932 |
| 5,000 | 97 | 78 | 846 | 200.064290 |
| 20,000 | 233 | 187 | 2,703 | 495.004677 |
| 100,000 | 669 | 548 | 9,715 | 1,481.308206 |

For the cumulative check, the \(97\) selected terminal events gave both sides of (19) equal to \(24{,}942\); the largest position reuse multiplicity was \(97\).

A search at the four sampled horizons found no visited source satisfying both
\[
P_N(d)\ge2C_N(d)
\quad\text{and}\quad
C_N(e)<C_N(d)\ \text{for every proper divisor }e.
\]
Thus the explicit counterexample in §4 is a **counter-array relaxation**, not an observed counterexample in the computed sequence.

The zeta roots and derived decimals were evaluated at \(60\)-digit working precision. The proofs use their exact defining equations.


Prior-work searches on **2026-12-06** covered:

- OEIS: `site:oeis.org/A384336`;
- arXiv: `"A384336" site:arxiv.org`;
- the specified repository: `"A384336" "the-omega-institute/trureturing"`;
- Left to Solve: an A384336 pull-request URL search, followed by `"A384336" "lefttosolve2/open-math-agents"`.

The latter three searches returned no results. The [OEIS entry for A384336](https://oeis.org/A384336) supplies the defining recurrence and records infinite recurrence of values other than \(1,2\) as conjectural. These searches are limited, and no global novelty claim is made. Execution timestamps read with the prescribed JST command were **12:15:42 JST** and **12:20:59 JST**.
