> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. It concerns the parent sequence A124056. **It has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# Executive summary

- **Main target unresolved:** this report does not prove that \(7\) occurs infinitely often in A124056.
- **PROVED:** under \(W:\mu(7)<\infty\), the emitter set is either \(\{3,4,5\}\) or \(\{3,4,5,e\}\), where \(e\ge11\) and \(3,4,5\nmid e\).
- **PROVED:** sufficiently large primes have three or four visits. Exactly four compulsory visits are forced only in the four-emitter case.
- **PROVED:** in that saturated case, \(D_N(e)=O(\sqrt{D_N(3)}\log^4(D_N(3)+2))\). Consequently, for every fixed \(K\), the delivery of \(Km\) by \(3\) precedes the delivery of \(m\) by \(e\), for all sufficiently large \(m\).
- **NOT PROVED:** an ordering separating the streams from \(3,4,5\). In particular, a compulsory \(3\)-arrival does not force the prime-divisor count to equal one.
- **PROVED obstruction to transferring closure:** in the saturated case, every sufficiently large \(2p\) needs an extra arrival unless \(e=11\); every sufficiently large \(pq\), \(p\ne q\), needs an extra arrival unless \(e=14\). These extra arrivals occur before the last compulsory arrival.
- Thus nonclosed values in at least one of these families are unavoidable, rather than sparse exceptions.
- **NUMERICAL exhaustive enumeration:** all 45 specified small scalar models for \(2p,p^2,pq\) are nonempty. Complete transition rules and multiplicity tables appear below.
- **NUMERICAL searches:** all 57 variable-prime templates with at most four prime factors survived two specified ordering probes in both three- and four-stream models. Additional separated-prime searches also found surviving histories.
- **NUMERICAL verification:** generated \(1{,}000{,}001\) actual sequence terms; independently checked all \(1{,}000{,}000\) transitions by trial division. Every observed instance of the nine requested successor formulas passed.
- **Exact remaining gap:** neither completion of fourth prime visits sufficiently early, nor a contradiction from the necessary extra composite deliveries, has been established. The surviving local histories have not been extended to a global \(W\)-sequence.

# 1. Definitions, inputs, and corrections

Use the request’s one-based indexing:
\[
b(1)=1,\qquad
b(t+1)=\#\{j\le t:b(j)\mid b(t)\}.
\]
Set
\[
D_t(x)=\#\{j\le t:b(j)=x\},\qquad
\mu(x)=\lim_{t\to\infty}D_t(x),
\]
and
\[
U_t=D_t(3),\quad V_t=D_t(4),\quad Z_t=D_t(5).
\]

A value is **recurring** if its lifetime count is infinite. An **emitter** is a recurring value whose proper divisors all have finite lifetime counts.

The sequence-specific inputs inspected in the public repository are:

| Input | Lean name | Source |
|---|---|---|
| \(3\) recurs | `FactorCounting.Parent.three_rec` | `Landing/PW2.lean:21` |
| \(4\) recurs | `FactorCounting.Parent.four_infinite` | `Landing/PFour.lean:10` |
| \(5\) recurs | `FactorCounting.Parent.five_infinite` | `Landing/PFive.lean:148` |
| \(6\) recurs | `FactorCounting.Parent.six_infinite` | `Landing/P6Final.lean:58` |
| Prime successor formula | `FactorCounting.Parent.prime_succ` | `Landing/PBasic.lean` |
| \(4,2p,pq\) successor formulas | `four_succ`, `two_p_succ`, `pq_succ` in the same namespace | `Landing/PBasic.lean` |
| Prime-crossing inequality | `FactorCounting.Parent.prime_crossing` | `Landing/PCross.lean:34` |

These declarations were inspected, not recompiled. No Lean process was run. The elementary identities used below are also rederived.

The initial terms are \(1,1,2,3\). Subsequently, the two earlier ones and the current term contribute at least three to every successor. Therefore
\[
\mu(1)=2,\qquad \mu(2)=1,
\]
and
\[
b(t+1)=\sum_{d\mid b(t)}D_t(d). \tag{1}
\]
Also,
\[
b(t)\le t-1\qquad(t\ge2). \tag{2}
\]

Consequently:

| Request passage | Verdict | Correction |
|---|---|---|
| the request: “the \(k\)-th visit of a prime outputs \(k+1\)” | **WRONG** | It outputs \(k+2\). Already \(b(3)=2,\ b(4)=3\) is a counterexample. |
| Lines 20–21: “the first \(2p\) outputs \(4\)” as a rule in \(W\) | **GAP** | Its output is \(4+D_t(p)\). The conclusion \(D_t(p)=0\) belongs to the stronger counter-world used to prove recurrence of \(5\). |
| Line 21: “the third visit of \(pq\) outputs \(11\)” | **GAP** | Its output is \(5+D_t(p)+D_t(q)\); it equals \(11\) when the prime-count sum is six. |
| Lines 22–23: emitters “among \(\{2,3,4,5,6,\ldots\}\)” | **GAP** | \(2\) is finite, and \(6\) has the recurring proper divisor \(3\). Neither is an emitter. |

ANS-013, lines 175–194, gives the correct emitter case split. ANS-016, lines 95–143, gives the correct prime-square timing criterion.

# 2. The precise counter-world

Assume throughout the conditional arguments that
\[
W:\qquad \mu(7)<\infty.
\]

## Proposition 1 — PROVED: emitters and prime visits

Exactly one of the following emitter configurations holds:
\[
\mathcal E=\{3,4,5\}, \tag{3a}
\]
or
\[
\mathcal E=\{3,4,5,e\},\qquad
e\ge11,\quad 3\nmid e,\quad4\nmid e,\quad5\nmid e. \tag{3b}
\]

For all sufficiently large primes \(p\):

- in (3a), \(\mu(p)\in\{3,4\}\), with one compulsory arrival from each of \(3,4,5\), and at most one additional arrival;
- in (3b), \(\mu(p)=4\), with exactly one arrival from each emitter and no additional arrival.

**Proof.** The prime successor identity is
\[
b(t+1)=2+D_t(p)\qquad(b(t)=p).
\]
A fifth visit to a sufficiently large prime would therefore occur after the last \(7\) and output \(7\), which is impossible.

The values \(3,4,5\) are emitters: their proper divisors belong to \(\{1,2\}\). More generally, if \(a\) is an emitter, then after its proper-divisor counts stabilize its successive outputs are
\[
D_t(a)+c_a,\qquad
c_a=\sum_{\substack{d\mid a\\d<a}}\mu(d).
\]
They are consecutive and unbounded. Thus every emitter delivers every sufficiently large integer once.

Five emitters would deliver five visits to every sufficiently large prime. Hence there are at most four emitters. An additional emitter cannot be divisible by any of \(3,4,5\). The values below \(11\) are excluded by these divisibility restrictions and the finiteness of \(1,2,7\).

Three or four distinct compulsory sources give the asserted lower bounds, and the fifth-visit prohibition gives the upper bound. ∎

In particular, \(W\) does **not** itself imply saturation.

## Proposition 2 — PROVED: the bounded forbidden-output rule

Define
\[
S_0=3\mathbb N_{>0}\cup4\mathbb N_{>0}\cup5\mathbb N_{>0},
\]
and, in the saturated case,
\[
S_e=S_0\cup e\mathbb N_{>0}.
\]

Every fixed integer outside the relevant set \(S_0\) or \(S_e\) is nonrecurring.

**Proof.** If \(x\) recurs, choose a divisor of \(x\) minimal among its recurring divisors. That divisor is an emitter, so one of the emitters in Proposition 1 divides \(x\). ∎

The quantifier matters. For every fixed finite bound \(B\), there is a time after which no value in
\[
[1,B]\setminus S
\]
occurs. This does **not** imply that every sufficiently late term belongs to \(S\).

All finite tables below use a bounded set of possible outputs, so this rule applies uniformly after enlarging the prime cutoff.

# 3. Compulsory streams and the clock order actually proved

Let \(A(m),B(m),C(m)\) denote the positions containing \(m\) immediately after \(3,4,5\), respectively. In the saturated case, let \(D(m)\) denote the eventual compulsory delivery by \(e\).

For sufficiently large \(m\), these positions exist, are distinct, and each stream increases strictly with \(m\). Their clocks are
\[
U_{A(m)}=m-2,\qquad
V_{B(m)}=m-3,\qquad
Z_{C(m)}=m-2, \tag{4}
\]
and
\[
D_{D(m)}(e)=m-c_e. \tag{5}
\]
Here the subscript \(D(m)\) is a time, not a divisor-counting operator.

The clocks follow directly from (1). At the arrival position, the relevant emitter count has not changed from its value at the preceding position.

## Proposition 3 — PROVED: separation of \(A\) from the fourth stream

In the saturated case, put \(H_N=D_N(e)\). Then
\[
H_N=O\!\left(\sqrt{U_N}\log^4(U_N+2)\right)=o(U_N). \tag{6}
\]
Consequently,
\[
\boxed{\forall K\ge1\ \exists M_K\ \forall m\ge M_K:
       A(Km)<D(m).} \tag{7}
\]

Here \(K,m\) are integers; primality is unnecessary.

**Proof.** The following reproduces the relevant argument of ANS-013, with index shifts absorbed into \(O(1)\).

First, for
\[
Q_N(x)=\sum_{d\mid x}D_N(d),
\]
unit increments of this counter give
\[
\pi(Q_N(x))
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)+D_{N+2}(3). \tag{8}
\]
Indeed, each crossed prime is either crossed at a proper-divisor visit, or is output by \(x\). In the latter case its first occurrence supplies a distinct occurrence of \(3\).

Chebyshev’s bounds and induction on \(x\) imply
\[
D_N(x)=O_x\!\left(U_N\log^{k_x}(U_N+2)\right) \tag{9}
\]
for some fixed \(k_x\), and specifically
\[
\sum_{x=3}^{10}D_N(x)=O\!\left(U_N\log^2(U_N+2)\right). \tag{10}
\]

Let \(R_N\) count sufficiently large primes whose lifetime visits are complete by \(N\). Then
\[
R_N=O\!\left(\sqrt{U_N}\log(U_N+2)\right). \tag{11}
\]
To see this, first suppose \(11\) is finite. For two completed primes of lifetime count three, the third \(pq\)-visit cannot follow their joint completion, because it would output \(11\). For two of lifetime count four, the first \(pq\)-visit cannot follow joint completion, for the same reason. In either case, the first product successor occurs by \(N+1\) and is at most \(10\). Distinct unordered pairs have distinct predecessor products. Thus
\[
\binom{R_{3,N}}2+\binom{R_{4,N}}2
\le \sum_{x=3}^{10}D_{N+1}(x).
\]
If \(11\) recurs, it is the fourth emitter, and \(13\) is finite. Use the third \(pq\)-visit, whose completed-prime successor would be \(13\), instead. Equation (10) proves (11).

Now write
\[
L=\min(U_N,V_N,Z_N,H_N),\qquad T=\min(U_N,H_N).
\]
Compulsory deliveries and the second and third prime successors give
\[
V_N+O(1)\ge \pi(T)-O(1),
\]
\[
Z_N+O(1)\ge \pi(\min(U_N,V_N,H_N))-O(1).
\]
All fixed-value counts have logarithm \(O(\log(U_N+2))\), by (9). Therefore
\[
L\gg \frac{T}{\log^2(U_N+2)},\qquad
\pi(L)\gg \frac{T}{\log^3(U_N+2)}.
\]
Every sufficiently large prime through \(L\) has received all four compulsory visits by \(N+1\), so (11) yields
\[
T=O\!\left(\sqrt{U_N}\log^4(U_N+2)\right).
\]
The right side is \(o(U_N)\); hence eventually \(H_N<U_N\), proving (6).

At \(D(m)\), equation (5) gives \(H=m-c_e\), while (6) gives \(U/m\to\infty\). The \(A\)-stream has therefore already delivered \(Km\), proving (7). ∎

**What this does not prove.** Neither \(V=o(U)\) nor \(Z=o(U)\) has been established here. Thus:

- the saturated prime-arrival order has the proved constraint \(A(p)<D(p)\);
- the positions of \(B(p)\) and \(C(p)\) remain uncontrolled;
- in the unsaturated case, the optional fourth arrival also has uncontrolled timing.

The local prime projection permits all twelve orderings of \(A,B,C,D\) respecting \(A<D\). This is a statement about the relaxation, not a claim that every ordering occurs in the actual counter-world.

# 4. Exact successor tables for the nine requested families

In this section \(p,q,r\) are distinct sufficiently large odd primes when distinctness is indicated. Every count is inclusive at the current visit time \(t\), and \(j=D_t(x)\) is the visit number of the source \(x\).

| Source \(x\) | Exact successor at visit \(j\) |
|---|---|
| \(2p\) | \(3+j+D_t(p)\) |
| \(p^2\) | \(2+j+D_t(p)\) |
| \(pq\) | \(2+j+D_t(p)+D_t(q)\) |
| \(3p\) | \(2+j+U_t+D_t(p)\) |
| \(4p\) | \(3+j+V_t+D_t(p)+D_t(2p)\) |
| \(2pq\) | \(3+j+D_t(p)+D_t(q)+D_t(2p)+D_t(2q)+D_t(pq)\) |
| \(pqr\) | \(2+j+D_t(p)+D_t(q)+D_t(r)+D_t(pq)+D_t(pr)+D_t(qr)\) |
| \(p^2q\) | \(2+j+D_t(p)+D_t(p^2)+D_t(q)+D_t(pq)\) |
| \(p^3\) | \(2+j+D_t(p)+D_t(p^2)\) |

These are **PROVED** by listing the divisors in (1). No correction term is omitted.

Compulsory arrivals are placed by the following exact rules:

1. Every emitter delivers every listed sufficiently large divisor node once.
2. Within an emitter’s stream, smaller numerical nodes precede larger ones.
3. In the saturated case, \(A(d)<D(d)\).
4. For a fixed multiplier \(k\), \(A(kp)<D(p)\) eventually.
5. Additional arrivals must be retained. Compulsory arrivals need not be the first visits.

For example, if \(A(3p)\) is visit \(j\), then
\[
b(A(3p)+1)=3p+j+D_{A(3p)}(p). \tag{12}
\]
In the saturated case, (7) bounds the last count by \(1,2,\) or \(3\); it does not force it to be one.

Similarly, at \(B(4p)\),
\[
b(B(4p)+1)=4p+j+D_{B(4p)}(p)+D_{B(4p)}(2p). \tag{13}
\]

The \(3p\) and \(4p\) rows are necessarily **parameterized**, rather than bounded-output tables. Since \(U_t,V_t\to\infty\), their outputs tend beyond every fixed bound as the prime parameter tends to infinity. Applying \(y\in S\) to these unbounded outputs would be invalid.

# 5. Complete finite local languages

The following specifies the languages exactly; the numerical tables enumerate these rules. They are necessary-condition models of \(W\), not characterizations of globally realizable sequence histories.

## 5.1 General transition rule and a rigorous stopping bound

For ordered variable divisor nodes
\[
x_1<\cdots<x_n,
\]
use a state
\[
(c_1,\ldots,c_n;\ a_1,\ldots,a_s),
\]
where \(c_i\) counts visits to \(x_i\), and \(a_\ell\) is the length of the completed initial part of emitter stream \(\ell\). Here \(s=3\) or \(4\).

A visit to \(x_i\) increments \(c_i\) and outputs
\[
y=b_i+1+\sum_{\substack{j\le i\\x_j\mid x_i}}c_j, \tag{14}
\]
using counts before the increment. The offset \(b_i\) contains the counts of fixed divisors.

An emitter label is allowed exactly at its next unfinished node. An additional-arrival label \(X\) is allowed at composite nodes; at prime nodes it is allowed only in the unsaturated model, subject to the total prime cap four.

For bounded-output nodes, require \(y\in S\). Impose the clock-order constraints from §3.

There is a finite cap without an arbitrary truncation. Suppose the variable proper-divisor count is at most \(P\), and the fixed offset is \(b\). Let \(F\) be the \((P+1)\)-st integer greater than \(b\) outside \(S\). Then
\[
y<F,\qquad c_i\le F-b-1. \tag{15}
\]

**Proof.** The successive outputs are
\[
b+j+q_j,\qquad 0\le q_1\le q_2\le\cdots\le P.
\]
Up to any output, the number of skipped integers above \(b\) is exactly \(q_j\), at most \(P\). Reaching or passing \(F\) would require skipping at least \(P+1\) forbidden integers. ∎

For the small models, a bound uniform in the unknown fourth emitter is also available. Among any list of primes other than \(3,5\), at most one can equal \(e\). Using the first \(P+2\) primes at least \(\max(7,b+1)\) gives:

- outputs below \(23\) for \(2p,p^2\);
- outputs below \(41\) for \(pq\).

Thus every possible fourth-emitter effect on these tables is covered by finitely many cases.

## 5.2 Exhaustive small tables — NUMERICAL

The nodes are \((p,x)\) for \(x=2p,p^2\), and \((p,q,pq)\), with \(p<q\), for \(pq\). All prime counts are capped at four. Terminal states have completed every compulsory stream; optional further target visits are included.

For \(2p\) in the saturated case, the stronger condition
\[
A(2p)<D(p)
\]
is imposed.

The resulting target lifetime multiplicities are:

| Emitter case | \(2p\) | \(p^2\) | \(pq\) |
|---|---|---|---|
| Unsaturated | \(3,4,5,6,8,9\) | \(3,4,5,6,7,9,10\) | \(3,4,\ldots,15\) |
| Saturated, \(e=11\) | \(4,5,9,11\) | \(4,5,6,10,12\) | \(5,6,8,10,11,12,14,15,17,18,20\) |
| Saturated, \(e=13\) | \(5,6,8,9,11\) | \(4,6,7,9,10,12\) | \(5,6,8,10,11,14,15,16,17,18,20\) |
| Saturated, \(e=14\) | \(5,7,8,9,11\) | \(4,6,8,9,10,12\) | \(4,5,6,8,10,11,14,15,17,18\) |
| Saturated, \(e=17\) | \(5,9,10,11\) | \(4,6,10,11,12\) | \(5,6,7,8,10,11,14,15,17,18\) |
| Saturated, \(e=19\) | \(5,9\) | \(4,6,10\) | \(5,6,8,9,10,11,14,15,17,18\) |
| Saturated, \(e=22\) | \(5,9\) | \(4,6,10\) | \(5,6,8,10,11,12,14,15,17,18\) |
| Saturated, \(e=23\) | \(5,9\) | \(4,6,10\) | \(5,6,8,10,11,13,14,15,17,18\) |
| Saturated, \(e=26\) | \(5,9\) | \(4,6,10\) | \(5,6,8,10,11,14,15,16,17,18\) |
| Saturated, admissible \(e\ge29\) | \(5,9\) | \(4,6,10\) | \(5,6,8,10,11,14,15\) |

The computation visited **45,660 states across 45 cases**. None of these languages was empty.

For the last row, \(e=29,31,34,37,38\) were enumerated individually. Values \(e\ge41\) cannot affect an output below \(41\), so they share the base table.

Examples of surviving four-stream words, using \(X\) for an additional arrival, are
\[
2p:\quad 5_A,6_X,8_B,10_C,12_D,
\]
\[
p^2:\quad 4_A,6_B,8_C,10_D,
\]
\[
pq:\quad 5_A,8_B,10_X,12_C,15_D.
\]
All their outputs belong to \(S_0\), so these examples survive every fourth-emitter choice.

## 5.3 Separated-prime tables

Fix \(x\) whose divisors all have finite lifetime counts. Choose a prime \(r\) sufficiently large that all visits to those fixed divisors precede every visit to a value divisible by \(r\).

For nodes \(dr\), \(d\mid x\), the exact fixed offset is
\[
b_d=\sum_{a\mid d}\mu(a), \tag{16}
\]
and the transition is
\[
y=b_d+1+\sum_{a\mid d}c_{ar}. \tag{17}
\]
In the saturated case, impose
\[
A(xr)<D(r).
\]
Thus the entire relevant \(A\)-stream precedes the first relevant \(D\)-arrival.

This is the parent’s precise version of the prime-adjunction language.

For example, when \(\mu(p)=4\), the separated product \(pr\) has offset \(6\). With bounded outputs restricted to \(S_0\), exhaustive enumeration leaves exactly
\[
\mu(pr)=6,
\]
with a surviving word
\[
8_A,9_X,10_X,12_B,15_C,16_D. \tag{18}
\]
The prime counts at these visits can be
\[
1,1,1,2,4,4.
\]
In particular, the two middle extra arrivals are essential in this example.

Further exhaustive \(S_0\)-language calculations gave:

| Target | Fixed lifetime parameter | Possible target multiplicities |
|---|---:|---|
| \(p^2r\) | \(\mu(p^2)=4\) | \(5,7,8,10,12,13\) |
| \(p^2r\) | \(\mu(p^2)=6\) | \(5,6,8,10,11,13,14\) |
| \(p^2r\) | \(\mu(p^2)=10\) | \(4,6,7,9,10,14\) |
| \(2pr\) | \(\mu(2p)=5\) | \(4,5,6,8,9,11,12,13,14,15,17,18,19,20,21,23,24,25,26\) |
| \(2pr\) | \(\mu(2p)=9\) | \(4,5,7,8,9,10,11,13,14,15,16,17,19,20,21,22,25\) |
| \(pqr\) | \(\mu(pq)=6\) | \(4,7,8,10,12,13,16,18,19,20,22,23,24,25\) |

These six enumerations visited respectively
\[
1947,\ 2202,\ 2435,\ 55509,\ 58447,\ 27051
\]
states. They retained all relevant variable divisor nodes and their stated lifetime sets. They were exhaustive for those specifications.

For small exceptional emitters, allowing additional outputs divisible by \(e\) can enlarge these \(S_0\)-languages. The displayed surviving histories remain valid local witnesses.

# 6. Products of at most four primes

Every template was represented as
\[
2^a3^b5^c\prod_{i=1}^{k}p_i^{\lambda_i},
\qquad
1\le a+b+c+\sum_i\lambda_i\le4,
\]
where the \(p_i\) are distinct large primes and \((\lambda_i)\) is a partition.

There are:

- 34 fixed-only templates;
- 57 templates with a variable prime;
- among the latter, 17 without a fixed recurring divisor and 40 containing a factor \(3,4,\) or \(5\).

For each of the 57 variable templates, the program constructed histories in both the three- and four-stream models, for two specified numerical divisor orderings: close prime representatives and widely separated representatives. This produced **228 witnesses**.

For the 17 bounded-output templates, every output was required to belong to \(S_0\). These templates are
\[
\begin{gathered}
p,\ p^2,\ pq,\ p^3,\ p^2q,\ pqr,\ p^4,\ p^3q,\ p^2q^2,\ p^2qr,\ pqrs,\\
2p,\ 2p^2,\ 2pq,\ 2p^3,\ 2p^2q,\ 2pqr.
\end{gathered}
\]

For the other 40 templates, recurring fixed-divisor counts were parameters. The constructed traces enforced the \(A,B,C\) clock identities; their unbounded outputs were not incorrectly filtered by membership in \(S_0\). In four-stream traces, the \(A\)-clock could advance beyond the finite node list before \(D\), consistently with (7).

**Scope limitation:** these were existence searches at specified divisor orderings, not exhaustive enumeration of every numerical ordering or every history. The transition system in §5 defines the other cases, but their complete reachable-state sets were not all computed.

Additional separated-prime searches found:

| Target | Fixed-data choice | One surviving target word |
|---|---|---|
| \(p^3r\) | \(\mu(p)=4,\ \mu(p^2)=4,\ \mu(p^3)=5\) | \(28_A,30_X,32_X,33_X,35_X,36_X,39_B,40_X,42_C,45_D\) |
| \(2p^2r\) | \(\mu(p)=4,\ \mu(p^2)=4,\ \mu(2p)=5,\ \mu(2p^2)=4\) | \(35_A,48_B,52_D,55_C\) |
| \(p^2qr\) | \(\mu(p)=\mu(q)=4,\ \mu(p^2)=4,\ \mu(pq)=6,\ \mu(p^2q)=5\) | \(44_A,48_B,57_X,60_D,63_C\) |
| \(pqrs\) | Fixed primes have count \(4\), fixed pair products count \(6\), fixed triple product count \(4\) | \(56_X,57_X,60_A,80_C,88_B,93_X,95_D\) |

The full traces include every variable proper-divisor visit. They were independently replayed against (17), the compulsory-stream order, and the \(S_0\) restriction.

An initial state search reached a ceiling of 300,001 states for three of these cases. A subsequent schedule search found witnesses after 70, 5,460, and 8,134 schedules, respectively. No search ceiling was treated as an empty-language result.

These computations do not prove that the selected fixed lifetime data occur in \(W\), or that the local traces extend globally.

# 7. Closure gives an obstruction to the proposed transfer

Call a sufficiently large value **closed** if its only visits are its compulsory emitter arrivals.

## Theorem 4 — PROVED: unavoidable additional arrivals

Assume the saturated case \(\mathcal E=\{3,4,5,e\}\). There is \(P\) such that:

1. If \(e\ne11\), every prime \(p>P\) has an additional arrival to \(2p\) before its last compulsory arrival.
2. If \(e\ne14\), every pair of distinct primes \(p,q>P\) has an additional arrival to \(pq\) before its last compulsory arrival.

**Proof.**

At the last compulsory arrival to \(2p\), all four emitters have already delivered \(p\), since each stream reaches \(p\) before \(2p\). Thus \(D_t(p)=4\).

If no extra \(2p\)-arrival had occurred, this would be visit four and would output
\[
3+4+4=11.
\]
When \(e\ne11\), the fixed value \(11\) is finite. Choosing \(P\) beyond its last occurrence gives a contradiction.

Likewise, at the last compulsory arrival to \(pq\), both prime counts are four. With no earlier extra arrival, the successor would be
\[
2+4+4+4=14.
\]
The value \(14\) has only the proper divisors \(1,2,7\), all finite in \(W\). Hence, if \(14\) recurred, it would itself be the fourth emitter. Thus \(e\ne14\) makes \(14\) finite, giving the second contradiction. ∎

The following are therefore genuinely **empty sublanguages**, with paper proofs:

\[
\boxed{\text{closed }2p\text{ histories when }e\ne11;}
\]
\[
\boxed{\text{closed }pq\text{ histories when }e\ne14.}
\]

However, the full languages survive by admitting additional arrivals.

Because \(e\) cannot be both \(11\) and \(14\), at least one entire family necessarily remains nonclosed. This is the opposite of the sparse-exception premise used in the lagged-sequence argument.

For example, fix one prime \(p_0>P\). If \(e\ne14\), all products
\[
p_0q\le X,\qquad q>P,\ q\ne p_0,
\]
are nonclosed. Chebyshev’s lower bound gives
\[
\#\{\text{such nonclosed values}\}\gg_{p_0}\frac{X}{\log X}. \tag{19}
\]
If \(e=14\), the nonclosed \(2p\) family supplies the same lower-bound scale.

Thus an exception estimate \(o(X/\log^2X)\) for both these families is impossible in the saturated counter-world.

There is also a finite-time version. Put
\[
L_N=\min(U_N+2,V_N+3,Z_N+2,H_N+c_e).
\]
After discarding a fixed initial segment, every target at most \(L_N\) has received all four compulsory deliveries by \(N+1\). The extra arrivals forced above have already happened by then. This is a real delivery demand, but no contradictory upper bound for its suppliers has been proved.

## The unsaturated closure rule

If \(pq\) is closed in the three-emitter case, its last compulsory visit is visit three. At that time each prime has count three or four, so its successor is
\[
5+D_t(p)+D_t(q)\in\{11,12,13\}.
\]
Both \(11\) and \(13\) are finite. Therefore a sufficiently large closed \(pq\) requires
\[
D_t(p)+D_t(q)=7. \tag{20}
\]

Exactly one of its prime factors has already received the additional fourth arrival. In particular, a product of two primes of lifetime count three cannot be closed.

This constrains closed values; it does not show that closed values predominate.

# 8. Why Chen’s theorem does not complete the transfer

The relevant linear-form Chen theorem supplies many primes \(p\) for which a fixed admissible affine form \(ap+b\) is prime or a product of two large primes. A precise version is stated as Theorem 6 in [Garcia–Luca–Shi–Udell, citing Friedlander–Iwaniec](https://arxiv.org/pdf/1906.05927#page=7).

There are two distinct missing steps here.

First, the parent does not have a forced single affine output at the first compulsory \(3p\)-arrival. Equation (12) gives, when that arrival is visit one,
\[
3p+2,\quad 3p+3,\quad\text{or }3p+4
\]
in the saturated case. The middle possibility is always divisible by \(3\). No result here forces the prime count to be one on a sufficiently large set of parameters.

Second, even when an affine output is identified:

- a large **prime** cannot be an additional output in the saturated case, because its four compulsory visits exhaust its budget;
- a large **semiprime** is not thereby prohibited;
- indeed, when \(e\ne14\), Theorem 4 forces every sufficiently large distinct-prime semiprime to be nonclosed.

Thus “prime or semiprime” cannot be replaced by “closed value.” When \(e=14\), semiprime closedness is possible but has not been proved typical. In the unsaturated case, even a prime output can simply consume the permitted additional prime visit.

Accordingly, no Chen-derived lower bound for additional \(3p\)-arrivals is claimed here. The exact failing implication is
\[
\Omega(ap+b)\le2
\quad\not\Longrightarrow\quad
ap+b\text{ is closed}.
\]

# 9. Comparison with the prime-square timing criterion

## Theorem 5 — PROVED: unconditional timing criterion

Let \(t_k(p)\) be the \(k\)-th visit time to an odd prime \(p\), and let \(s(p^2)\) be the first visit time to \(p^2\). Then
\[
\#\{p\text{ odd prime}:t_k(p)<s(p^2)\le N-1\}
\le D_N(k+3). \tag{21}
\]

Consequently, if infinitely many odd primes satisfy
\[
t_4(p)\le p^2,
\]
then \(7\) recurs.

**Proof.** Every integer occurs because the recurring emitter \(3\) delivers it.

At \(s=s(p^2)\), the successor is
\[
3+D_s(p).
\]
If \(D_s(p)=k\), this is \(k+3\). If \(D_s(p)\ge k+1\), the \((k+1)\)-st prime visit before \(s\) already output \(k+3\). Assign that successor position to \(p\).

For different primes, the assigned predecessors belong to distinct values \(p,p^2\), so the assignments are injective. This proves (21).

Finally, (2) gives \(s(p^2)\ge p^2+1\), so \(t_k(p)\le p^2\) implies \(t_k(p)<s(p^2)\). ∎

This independently confirms ANS-016, lines 95–143.

Under \(W\), one also obtains, for all sufficiently large primes,
\[
T(p)>p^2, \tag{22}
\]
where \(T(p)\) is the last prime visit.

Indeed, write \(c=\mu(p)\in\{3,4\}\), and use visit \(j=5-c\) to \(p^2\). It exists because there are at least three compulsory square arrivals. If the prime were already complete, its successor would be
\[
2+(5-c)+c=7.
\]
Thus this square visit precedes \(T(p)\), proving (22).

The remaining sufficient target is therefore precise:
\[
\boxed{\#\{p:t_4(p)\le p^2\}=\infty.} \tag{23}
\]
The local delivery calculations do not establish it.

# 10. Actual-sequence verification

**NUMERICAL.** I generated the first \(1{,}000{,}001\) terms, retaining the extra term to check successors through \(N=1{,}000{,}000\).

| Check | Result |
|---|---:|
| Direct computation from eligible earlier indices | First 2,001 terms agree |
| Independent trial-divisor verification | All 1,000,000 transitions agree |
| Consecutive-successor increment identity | 967,599 repeated-source comparisons pass |
| Emitter clock identities | 9,022 visits checked |
| Maximum among the first \(N\) terms | 63,255 |
| \(b(N+1)\) | 3,002 |
| \(D_N(1),D_N(2)\) | \(2,1\) |
| \(D_N(3),D_N(4),D_N(5),D_N(6),D_N(7)\) | \(3441,2912,2669,2529,2382\) |

The increment identity checked was
\[
y_{j+1}-y_j
=
1+\sum_{\substack{d\mid x\\d<x}}
\bigl(D_{t_{j+1}}(d)-D_{t_j}(d)\bigr).
\]

For the requested families, prime parameters were at least \(7\), and distinct where indicated:

| Family | Distinct source values observed | Visits whose formula was checked | First-successor range |
|---|---:|---:|---:|
| \(2p\) | 1,861 | 75,002 | 4–36 |
| \(p^2\) | 37 | 4,083 | 13–425 |
| \(pq\) | 3,948 | 101,205 | 39–2,481 |
| \(3p\) | 1,339 | 52,124 | 14–3,467 |
| \(4p\) | 1,003 | 39,774 | 26–2,972 |
| \(2pq\) | 1,947 | 46,358 | 71–4,529 |
| \(pqr\) | 774 | 10,409 | 379–5,364 |
| \(p^2q\) | 299 | 7,603 | 133–3,689 |
| \(p^3\) | 7 | 505 | 76–1,071 |

Additional compulsory-arrival checks passed for:

- 186 arrivals \(A(3p)\), verifying (12);
- 126 arrivals \(B(4p)\), verifying (13);
- 96 arrivals from \(5\) to \(5p\), verifying the analogous formula \(5p+j+D_t(p)\).

There were **2,303 observed primes \(p\ge7\)** whose fourth visit occurred within the computed prefix and by time \(p^2\). This is finite-prefix evidence, not proof of (23).

The timing-criterion injection was checked for \(k=1,\ldots,6\). All 37 observed prime-square first visits with \(p\ge7\) satisfied the corresponding antecedent for each of these six \(k\).

The binary contains \(N+1\) unsigned 32-bit terms. Its SHA-256 is
```text
2ea91b295e4815613d89893f0690900fc36fed6c1b818663e7c0a638fa979346
```

The actual sequence is not a simulation of \(W\). No asymptotic counter-world claim is inferred from these data.

# 11. Remaining gaps, artifacts, and scope

The unresolved steps are:

| Proposed step | Status |
|---|---|
| Infer four emitters from \(7\) finite | **GAP:** the three-emitter case remains. |
| Infer a fixed order of the \(3,4,5\) streams | **GAP:** only separation from the fourth stream was proved. |
| Force the divisor state at \(A(xr)\) from compulsory arrivals alone | **GAP:** other compulsory streams and additional arrivals can intervene. |
| Treat nonclosed \(2p,pq\) as sparse exceptions in every saturated case | **WRONG:** Theorem 4 forces at least one whole family to be nonclosed. |
| Convert Chen almost-prime outputs into forbidden additional deliveries | **GAP:** the required closure theorem is absent. |
| Infer global consistency from a surviving finite history | **GAP:** suppliers and the full recurrence remain unconstructed. |
| Infer an empty language from a search ceiling | **WRONG:** no such inference was made. |

Quantitatively, the previously identified obstacles remain:

- in the saturated case, a lower bound exceeding
  \[
  O(\sqrt{U_N}\log^4(U_N+2))
  \]
  for the fourth emitter would contradict Proposition 3;
- in the unsaturated case, sufficiently many completed primes would contradict (11);
- alternatively, proving (23) would settle the target directly.

Programs and outputs (not included here):

- [Sequence generation and family checks](sequence_check.py)
- [Independent trial-division and witness audit](independent_audit.py)
- [Small local languages and template search](local_search.py)
- [Separated-prime enumeration](adjunction_search.py)
- [Four-factor schedule search](adjunction_schedules.py)
- [Actual-sequence results](sequence_results.json)
- [Independent audit results](audit_results.json)
- [Complete small-model multiplicity profiles](scalar_results.json)
- [Separated scalar results](separated_scalar_results.json)
- [Template witnesses](witness_results.json)
- [Exhaustive adjunction results](adjunction_results.json)
- [Four-factor witnesses](four_factor_schedules.json)

The prior-work search covered OEIS, arXiv, the `the-omega-institute/trureturing` repository, and Left to Solve pull-request searches for A124056 and the parent problem identifier. The [OEIS entry](https://oeis.org/A124056) confirms the defining sequence. The indexed searches did not establish any additional recurrence theorem used here; no novelty claim is made. No MathOverflow page or Stack Exchange API was opened.

The final audit timestamp, read with the prescribed command, was **2026-12-06 11:13:36 JST**.

**Final status:** the requested transfer has been investigated and its principal closure obstruction proved, but recurrence of \(7\) remains unresolved.
