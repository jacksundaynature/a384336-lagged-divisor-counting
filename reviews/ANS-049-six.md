> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human. Its §§1–7 (the elementary proof that 6 occurs infinitely often in A384336) were checked by Claude (`ANS-046-claude-referee-of-ANS-049.md`): correct; the theorem is now also a Lean theorem (`six_infinite`, `notes/14_six_infinite.md`). §§8–10 have not been refereed. Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

PROVED: 6 occurs infinitely often in A384336.

**Executive summary**

- The proof uses the accepted recurrence of \(3,4,5\).
- Assume \(6\) occurs finitely often, and write
  \[
  U=C_N(3),\qquad V=C_N(4),\qquad Z=C_N(5).
  \]
- ANS-047’s two bounds are correct:
  \[
  V\ll \sqrt U(\log U)^2,\qquad Z\gg U/\log U.
  \]
- The missing observation is the unconditional second-prime-visit inequality
  \[
  \boxed{V\ge \pi(\min(U,Z))-3.}
  \]
  Both the \(3\)-stream and the \(5\)-stream deliver each prime up to their common frontier. Its second visit produces \(4\).
- Consequently,
  \[
  V\gg U/(\log U)^2,
  \]
  contradicting the displayed upper bound.
- The complete argument, including independent proofs of the bounds imported from ANS-047, appears below.
- **Choice of approach:** I first enumerated the fresh-semiprime histories. The profile \(3,9,10,12\) survives without an output in the proposed \(4\)-budgeted class. I therefore switched to line 3: counting first, second, and third prime visits simultaneously closes the contradiction.
- Neither an \(o(U)\) count of fresh semiprimes nor an ordering between \(U\) and \(Z\) is required.
- **Numerical:** independent generation through position \(1{,}000{,}001\), unconditional identity checks, and two finite enumeration procedures passed.
- This is a paper proof. No Lean formalization or Lean run was performed here.
- The conclusion concerns finiteness of \(6\), not the weaker prime-cap hypothesis \(W_3\) by itself.

**1. Definitions, accepted inputs, and elementary prime bounds**

Use one-based indexing:
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}\quad(t\ge2).
\]
This is the defining recurrence of [OEIS A384336](https://oeis.org/A384336).

Put
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d).
\]
Then
\[
a(t+1)=F_t(a(t))-1. \tag{1}
\]

The accepted foundational facts are:

1. \(1\) occurs exactly three times and \(2\) exactly twice, all by position \(5\).
2. \(3,4,5\) occur infinitely often.

Thus, for \(N\ge5\),
\[
C_N(1)=3,\qquad C_N(2)=2.
\]

At its \(j\)-th visit, an odd prime \(p\) outputs \(j+2\). In particular, the first, second, and third visits output \(3,4,5\), respectively. The streams from \(3,4,5\) have outputs
\[
j+2,\qquad j+4,\qquad j+2,
\]
respectively. Each therefore delivers every sufficiently large integer exactly once.

For \(e\in\{3,4,5\}\), let \(A_e(x)\) be its delivery position at a sufficiently large integer \(x\). Within each stream,
\[
x<y\quad\Longrightarrow\quad A_e(x)<A_e(y). \tag{2}
\]

Throughout the proof,
\[
U_N=C_N(3),\quad V_N=C_N(4),\quad Z_N=C_N(5),
\]
and \(U_N\to\infty\).

Only the elementary bounds
\[
\pi(x)\ge c\,\frac{x}{\log x}\quad(x\ge x_0), \tag{3}
\]
and
\[
\pi(x)\le m\quad\Longrightarrow\quad
x\le C(m+1)\log(m+2) \tag{4}
\]
are needed, for absolute positive constants.

For completeness, the lower bound follows from
\[
\frac{4^n}{2n+1}\le {2n\choose n}\le (2n)^{\pi(2n)}.
\]
For the upper estimate on the binomial coefficient, each prime contributes at most \(2n\): in Legendre’s formula, each summand for its valuation is \(0\) or \(1\). Taking logarithms proves (3), first at even integers and then generally. Monotonicity of \(x/\log x\) gives (4).

All subsequent asymptotic assertions under the contradiction hypothesis mean: there exist constants and a horizon threshold, independent of \(N\), such that the assertion holds at every horizon beyond that threshold.

**2. The prime-clock inequalities — PROVED unconditionally**

Let
\[
D_N=\max(U_N,V_N,Z_N),\qquad
K_N=\operatorname{median}(U_N,V_N,Z_N),\qquad
L_N=\min(U_N,V_N,Z_N).
\]

For every \(N\ge7\),
\[
\boxed{
\begin{aligned}
U_N&\ge\pi(D_N)-3,\\
V_N&\ge\pi(K_N)-3,\\
Z_N&\ge\pi(L_N)-3.
\end{aligned}} \tag{5}
\]

**Proof.** At horizon \(N-2\), the three output frontiers are
\[
C_{N-2}(3)+2,\qquad C_{N-2}(4)+4,\qquad C_{N-2}(5)+2.
\]
Each is at least the corresponding count at horizon \(N\), because a count increases by at most two over two positions.

Consequently:

- every prime \(7\le p\le D_N\) has received at least one stream delivery by position \(N-1\);
- every prime \(7\le p\le K_N\) has received at least two;
- every prime \(7\le p\le L_N\) has received all three.

The corresponding first, second, and third prime visits have successors \(3,4,5\) by position \(N\). Different primes give different successor positions. Subtracting the three primes \(2,3,5\) proves (5). ∎

Two consequences will be used:
\[
D_N\ll U_N\log(U_N+2), \tag{6}
\]
by prime inversion, and
\[
\boxed{V_N\ge\pi(\min(U_N,Z_N))-3,} \tag{7}
\]
because \(K_N\ge\min(U_N,Z_N)\).

Equation (7) is the closing observation absent from ANS-047’s terminal argument. It requires neither prime saturation nor an ordering of the \(3\)- and \(5\)-streams.

**3. Consequences of assuming finitely many 6s — PROVED**

Assume, for contradiction,
\[
F_6:\qquad \#\{n:a(n)=6\}<\infty.
\]

There is a cutoff \(P_0\) such that every prime \(p\ge P_0\) has exactly three visits, namely its deliveries from \(3,4,5\).

Indeed, a fourth visit to an odd prime outputs \(6\). Distinct primes with fourth visits supply distinct occurrences of \(6\), so only finitely many primes can have four visits. Each remaining sufficiently large prime receives the three compulsory deliveries.

It follows that
\[
\boxed{\text{No source outside }\{3,4,5\}
\text{ ever outputs a prime }p\ge P_0.} \tag{8}
\]
Such an output would be an additional arrival, distinct from all three compulsory arrivals, including those occurring later.

The emitters are therefore exactly \(3,4,5\). Also, every fixed integer outside
\[
S=3\mathbb N\cup4\mathbb N\cup5\mathbb N
\]
has finite multiplicity. To prove this, if such an integer recurred, choose a divisor minimal among its recurring divisors. Its proper-divisor counts would stabilize, after which its outputs would be consecutive and unbounded. This would produce an additional delivery to every sufficiently large prime, contradicting (8).

In particular, \(7,11,13\) each occur finitely often. Fix a position \(T\ge5\) after which none of
\[
6,\quad7,\quad11,\quad13 \tag{9}
\]
occurs.

Whenever necessary, enlarge a prime cutoff beyond every sequence value appearing through position \(T\). All visits to the parameter primes and their products then occur after the forbidden outputs in (9) have disappeared. This uses a finite set of forbidden values, not an assertion that the entire tail lies in \(S\).

**4. The count of 8 is controlled by the 4-clock — PROVED under \(F_6\)**

For all sufficiently large \(N\),
\[
\boxed{C_N(8)\ll (V_N+1)\log(V_N+2).} \tag{10}
\]

**Proof.** For a fixed source \(x\), each occurrence of a divisor of \(x\) increases \(F_t(x)\) by exactly one. The pre-values of these events through horizon \(N\) are
\[
0,1,\ldots,F_N(x)-1.
\]
At an own event \(a(t)=x\), the pre-value is the output \(a(t+1)\).

For \(x=8\), the proper-divisor events number
\[
C_N(1)+C_N(2)+C_N(4)=5+V_N.
\]
Every prime below \(F_N(8)\) is therefore either an output of \(8\), or the pre-value of one of these proper-divisor events.

By (8), prime outputs of \(8\) are below \(P_0\). Moreover, a source’s outputs are distinct. Hence
\[
\pi(F_N(8)-1)\le \pi(P_0-1)+5+V_N.
\]
Apply (4) and use \(C_N(8)\le F_N(8)\). ∎

**5. A bound on the smallest clock — PROVED under \(F_6\)**

For all sufficiently large \(N\),
\[
\boxed{L_N\ll\sqrt{U_N}(\log U_N)^2.} \tag{11}
\]

**Proof.** Choose a fixed cutoff \(P\ge P_0\), larger than every value appearing through position \(T\).

For distinct primes \(p,q\ge P\), the first visit to \(pq\) must precede completion of the three visits to both primes. Otherwise, its first three visits would output
\[
9,\quad10,\quad11,
\]
because both prime counts would already equal three. All three visits must exist, owing to the compulsory streams, and the third output is forbidden.

At the first visit to \(pq\), the output is
\[
3+C(p)+C(q).
\]
The prime-count sum is at most five, and outputs \(6,7\) are forbidden. Its first output therefore belongs to
\[
\{3,4,5,8\}. \tag{12}
\]

Now fix a sufficiently large horizon \(N\). Every prime
\[
P\le p\le L_N
\]
has completed its three visits by position \(N-1\), by the same two-position argument used in (5).

Every product of two distinct such primes has therefore already had its first visit, and its first successor is counted by horizon \(N\). Unique factorization makes the products distinct, and their successor positions are distinct. Thus, with
\[
B_N=\pi(L_N)-\pi(P-1),
\]
we have
\[
{B_N\choose2}
\le U_N+V_N+Z_N+C_N(8). \tag{13}
\]

By (6) and (10), the right side is
\[
O\!\left(U_N(\log U_N)^2\right).
\]
Since \(L_N\le D_N\ll U_N\log U_N\), we also have
\[
\log L_N=O(\log U_N).
\]
Applying (3) to the left side of (13) gives
\[
\frac{L_N^2}{(\log U_N)^2}
\ll U_N(\log U_N)^2,
\]
which proves (11). ∎

This independently recovers the needed part of ANS-047, Proposition 4.

**6. Local histories force a lower bound on the 5-clock — PROVED under \(F_6\)**

The essential local statement is:

> There exists \(Q\) such that, for every prime \(q\ge Q\), the first visit to \(2q\) occurs before the first visit to \(q\), and outputs \(5\).

Here is a complete proof with the compulsory arrivals retained.

Fix one prime \(p\ge P\), with \(p>2\). It has exactly three visits. Choose \(Q>p\) large enough that, for every prime \(q\ge Q\):

- all visits to \(pq\) follow the last visit to \(p\);
- all visits to \(pq\) and \(2q\) occur after \(T\);
- \(q\) has exactly its three compulsory visits.

Such a uniform \(Q\) exists: the relevant initial segments are finite, and their sequence values have a finite maximum.

At visit \(j\) to \(pq\), put \(c_j=C(q)\) at that visit. Its output is
\[
5+j+c_j,\qquad 0\le c_j\le3. \tag{14}
\]

The only possible complete history is
\[
\boxed{c=(2,2,2,3),\qquad y=(8,9,10,12).} \tag{15}
\]

To see this:

1. At the first visit, counts \(0,1\) output forbidden \(6,7\). Count \(3\) would give outputs \(9,10,11\) at the first three visits, which must all exist. Hence \(c_1=2\).
2. If \(c_2=3\), the third output is \(11\). Hence \(c_2=2\).
3. At the third visit, count \(3\) directly outputs \(11\). Hence \(c_3=2\).
4. These first three visits occur before the third visit to \(q\). Only two emitters have delivered \(q\), so at most two of these visits can be compulsory deliveries to \(pq\). A fourth visit is therefore required.
5. Its count must be \(3\), giving output \(12\); count \(2\) would output \(11\).
6. A fifth visit would output \(13\), so no fifth visit exists.

Exactly two of the first three visits are compulsory; the fourth carries the remaining compulsory delivery.

Let \(A,B\) denote the emitters supplying the first two visits to \(q\), and \(C\) the remaining emitter. Both
\[
A_A(pq),\quad A_B(pq)
\]
precede the third visit to \(q\). Since \(2q<pq\), stream ordering gives
\[
A_A(2q)<A_A(pq),\qquad
A_B(2q)<A_B(pq).
\]
Thus \(2q\) receives two compulsory arrivals before the third visit to \(q\).

At visit \(j\) to \(2q\), its output is
\[
4+j+C(q). \tag{16}
\]
The complete possibilities are:
\[
\begin{array}{c|c}
\text{Counts of }q&\text{Outputs}\\ \hline
(3,3,3)&(8,9,10)\\
(0,2,2,2,3)&(5,8,9,10,12).
\end{array} \tag{17}
\]

Here is a direct verification.

- At the first visit, counts \(1,2\) output forbidden \(6,7\). Thus the first count is \(0\) or \(3\).
- Starting at \(3\) gives \(8,9,10\); a fourth visit would output \(11\). This is the first row.
- Starting at \(0\) gives \(5\), and this visit is additional: no emitter can have delivered \(2q\) before delivering \(q\).
- At visit two, counts \(0,1\) are forbidden. Count \(3\) would allow at most three total visits before encountering \(11\), insufficient for the additional first visit and three compulsory arrivals. Hence the count is \(2\).
- The same compulsory-arrival count excludes \(3\) at visit three. At visit four, count \(3\) outputs \(11\). Therefore visits two through four all have count \(2\).
- At most two compulsory deliveries have occurred while the count is \(2\). A fifth visit is required; it has count \(3\) and outputs \(12\). A sixth would output \(13\).

The first row of (17) has no visit before the third visit to \(q\), contradicting the two compulsory arrivals established above. The second row is therefore forced.

This proves the local statement.

Its chronological windows, writing \(\tau_i(q)\) for the \(i\)-th visit to \(q\), are:

| Source | Visit positions | Compulsory labels |
|---|---|---|
| Fixed \(p\), sufficiently large \(q\): \(pq\) | Visits 1–3 lie strictly between \(\tau_2(q)\) and \(\tau_3(q)\); visit 4 follows \(\tau_3(q)\) | Visits 1–3 contain \(A,B\) and one additional arrival in some order; visit 4 is \(C\) |
| Forced history of \(2q\) | Visit 1 precedes \(\tau_1(q)\); visits 2–4 lie strictly between \(\tau_2(q)\) and \(\tau_3(q)\); visit 5 follows \(\tau_3(q)\) | Visit 1 is additional; visits 2–4 contain \(A,B\) and one additional arrival; visit 5 is \(C\) |

No relative order of the \(3\)- and \(5\)-clocks was used.

Now every prime
\[
Q\le q\le U_N+2
\]
has appeared by position \(N+1\), through the \(3\)-stream. Its associated first visit to \(2q\) outputs \(5\) strictly before the first visit to \(q\): its successor cannot itself be \(q\), since that successor is \(5\).

Hence the associated \(5\) occurs by position \(N\). Distinct primes give distinct source values \(2q\), and thus distinct successor positions. Therefore
\[
\boxed{Z_N\ge\pi(U_N+2)-\pi(Q-1).} \tag{18}
\]
In particular,
\[
\boxed{Z_N\gg U_N/\log U_N.} \tag{19}
\]

This independently proves the required part of ANS-047, Proposition 6.

**7. Contradiction — PROVED**

From (11),
\[
\min(U_N,V_N,Z_N)\ll\sqrt{U_N}(\log U_N)^2.
\]
But
\[
\frac{U_N}{\sqrt{U_N}(\log U_N)^2}\longrightarrow\infty
\]
and, by (19),
\[
\frac{Z_N}{\sqrt{U_N}(\log U_N)^2}
\gg\frac{\sqrt{U_N}}{(\log U_N)^3}\longrightarrow\infty.
\]
Thus, for every sufficiently large \(N\), the minimum must be \(V_N\), and
\[
V_N\ll\sqrt{U_N}(\log U_N)^2. \tag{20}
\]

On the other hand, (19) implies
\[
\min(U_N,Z_N)\gg U_N/\log U_N.
\]
Apply the unconditional inequality (7) and the prime lower bound:
\[
V_N
\ge\pi(\min(U_N,Z_N))-3
\gg\frac{U_N}{(\log U_N)^2}. \tag{21}
\]

Combining (20) and (21) gives
\[
\frac{\sqrt{U_N}}{(\log U_N)^4}\ll1.
\]
This is impossible because \(U_N\to\infty\).

Therefore \(F_6\) is false:
\[
\boxed{\forall B\ \exists n\ge B:\ a(n)=6.}
\]
**The value \(6\) occurs infinitely often.** ∎

**8. Exact prime/composite accounting and the relation to the requested clock system**

The preceding argument can also be expressed as an exact accounting system.

Under \(F_6\), enlarge \(P\) so that every prime \(p\ge P\) has exactly its three compulsory visits and satisfies the \(2p\) conclusion of Section 6.

At horizon \(N-2\), set
\[
f_3=C_{N-2}(3)+2,\qquad
f_4=C_{N-2}(4)+4,\qquad
f_5=C_{N-2}(5)+2,
\]
and sort these as
\[
d_N\ge k_N\ge \ell_N.
\]
For all sufficiently large \(N\), define \(R_j(N)\) to count occurrences of \(j\) through \(N\) whose predecessor is not a prime at least \(P\). Then
\[
\boxed{
\begin{aligned}
U_N&=\pi(d_N)-\pi(P-1)+R_3(N),\\
V_N&=\pi(k_N)-\pi(P-1)+R_4(N),\\
Z_N&=\pi(\ell_N)-\pi(P-1)+R_5(N).
\end{aligned}} \tag{22}
\]

Indeed, a prime has received at least one, two, or three deliveries by \(N-1\) precisely when it is below the largest, middle, or smallest frontier, respectively. Its corresponding successor is counted by \(N\).

All three residuals are nonnegative. Moreover, the fresh \(2p\) visits give
\[
R_5(N)\ge\pi(d_N)-\pi(P-1). \tag{23}
\]

This identifies the obstruction in the proposed fast-\(5\)-clock scenario. A large \(5\)-clock supplies many second prime visits in conjunction with the \(3\)-clock, forcing a large \(4\)-clock. The smallest-clock estimate forbids that configuration.

There is no need to prove
\[
Z_N=o(U_N\log U_N),
\]
or to determine whether \(U_N\ge Z_N\). The contradiction already follows from the weaker lower bound (19).

**9. Audit of the earlier steps and the abandoned semiprime route**

| Source passage | Verdict | Finding |
|---|---|---|
| ANS-047, lines 186–203: \(D_N\ll U_N\log U_N\) | **CORRECT** | Section 2 gives an unconditional version with explicit horizon handling. |
| ANS-047, lines 700–732: smallest-clock estimate | **CORRECT** | Section 5 rederives it under \(F_6\); the output \(6\) can then be removed from the first-output budget. |
| ANS-047, lines 768–815: slow \(4\)-clock and lower bound for \(5\) | **CORRECT** | The local histories and their chronological consequences are proved directly in Section 6. |
| ANS-047, lines 903–912: surviving fresh profiles | **CORRECT** | In particular, \(3,9,10,12\) defeats a blanket local claim that every fresh pair supplies a \(4\)-budgeted output. |
| ANS-047, lines 914–928: missing estimates for its terminal predecessor method | **CORRECT for that method** | Those estimates are unnecessary for the clock contradiction proved here. |

The missing closing step belongs immediately after ANS-047, line 815:
\[
V_N\ge\pi(\min(U_N,Z_N))-3
\gg U_N/(\log U_N)^2,
\]
contradicting its equation (49).

For clarity, the following stronger *local* assertion would be **WRONG**:

> Every admissible fresh-\(pq\) history contains an output driven only by the \(4\)-stream.

The profile
\[
s=(0,5,5,6),\qquad y=(3,9,10,12)
\]
is a counterexample to that local inference. One admissible stream ordering is
\[
\text{fresh }pq;\quad
p_A,q_A,p_B,q_B,p_C;\quad
(pq)_A,(pq)_B;\quad
q_C,(pq)_C.
\]
Every stream respects \(p<q<pq\), and all three compulsory product arrivals occur. None of the displayed outputs belongs to
\[
4\mathbb N\setminus(3\mathbb N\cup5\mathbb N).
\]
This is a local relaxation, not a constructed trajectory of the sequence. It explains the switch of method.

**Precisely what is reused from the proof of 5.** The accepted inputs are recurrence of \(3,4,5\), the frozen counts of \(1,2\), and the recurrence/counter identities in note 13, lines 51–81. Prime saturation, forbidden outputs, the \(8\)-count bound, and the needed local histories are re-proved above for \(F_6\).

The return lemma, crossing estimate, harmonic transfer, the density \(3/5\) of \(S\), and the bound \(M_N\le U_N^{1+\rho_E+o(1)}\) are not needed for this proof.

**10. Finite enumeration and numerical verification**

**Finite enumeration — numerical, with explicit rules.**

For odd squares and distinct-prime products, the enumerator used
\[
y_j=2+j+s_j,
\]
with nondecreasing states
\[
0\le s_j\le3\quad(p^2),\qquad
0\le s_j\le6\quad(pq).
\]
For \(2p\), it used
\[
y_j=4+j+s_j,\qquad 0\le s_j\le3.
\]

The rules were:

1. Every output lies in \(S\setminus\{6\}\).
2. The final state is the completed prime count.
3. Three distinct visits carry the compulsory arrivals.
4. At the \(k\)-th selected compulsory visit, the state is at least \(k\) for \(p^2,2p\), and at least \(2k\) for \(pq\).
5. Freshness means \(s_1=0\).

The enumeration is finite because \(r\) available proper-divisor events cannot skip \(r+1\) forbidden counter levels. The resulting maximum lengths are \(7\), \(10\), and \(5\), respectively.

Combinations-with-replacement enumeration and independent recursive enumeration produced identical profile sets:

| Family | All profiles | Fresh profiles |
|---|---:|---:|
| \(p^2\) | 6 | 4 |
| \(pq,\ p\ne q\) | 24 | 15 |
| \(2p\) | 2 | 1 |

For fresh \(pq\), an additional event-order enumerator tracked the three chains
\[
p_e<q_e<(pq)_e
\]
and retained the prime-count splits and compulsory labels.

A separate enumeration using only the forbidden set \(\{6,7,11,13\}\) reproduced exactly the histories (15) and (17) used in the proof. Their validity and exhaustiveness are also established by the written case arguments, so the theorem does not depend on trusting the enumeration code.

Artifacts:

- `local_enum.py`
- `Complete profiles and label placements`
- `Independent enumerator`
- `Independent enumeration results`

**Real-sequence checks — numerical.**

An independent C++ program generated the sequence through position \(1{,}000{,}001\) by summing the current counts over the divisors of the current source and subtracting one. A second generator used the literal eligible-history definition and agreed at all 1,999 generated positions through \(2{,}001\).

| Horizon \(N\) | \(C_N(3)\) | \(C_N(4)\) | \(C_N(5)\) | \(C_N(6)\) | Maximum through \(N\) |
|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 26 | 25 | 247 |
| 10,000 | 147 | 123 | 111 | 111 | 1,494 |
| 100,000 | 669 | 548 | 498 | 484 | 9,715 |
| 1,000,000 | 3,455 | 2,805 | 2,546 | 2,419 | 63,231 |

Also,
\[
a(1{,}000{,}001)=8192.
\]

The following checks passed:

| Check | Instances |
|---|---:|
| Recurrence evaluations, \(2\le t\le10^6\) | 999,999 |
| Odd-prime successor formula | 146,920 |
| Odd-semiprime successor formulas | 195,666 |
| \(2p\) successor formula | 79,556 |
| Emitter formulas for \(3,4,5\) | 8,806 |
| Exact skip identity at repeated source visits | 967,852 |
| Three inequalities (5), every \(7\le N\le10^6\) | 2,999,982 |
| Unconditional prime-crossing count for source \(8\) | 999,994 |

These are checks of unconditional identities and inequalities. They do not simulate or verify the false hypothesis \(F_6\).

Artifacts:

- `audit.cpp`
- `audit_results.txt`


**11. Prior-work search and scope**

During the search session on 2026-12-06, with recorded clock readings **14:11:31 JST**, **14:14:15 JST**, and a final reading **14:16:50 JST**, I searched:

- `site:oeis.org/A384336`
- `site:arxiv.org "A384336"`
- `site:github.com/the-omega-institute/trureturing "A384336"`
- `site:github.com/lefttosolve2/open-math-agents/pull "A384336"`

The OEIS result supplied the defining recurrence and its published recurrence conjecture. The three other targeted queries returned no results when repeated separately from the OEIS query. These indexed searches are not an exhaustive priority search, and no global novelty claim is made.

The mathematical result established here is the requested extension of the accepted recurrence range:
\[
\boxed{\text{Every value }m\in\{3,4,5,6\}\text{ occurs infinitely often in A384336.}}
\]