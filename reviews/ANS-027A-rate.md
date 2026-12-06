> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. It was written blind, without access to our notes. Its Lemmas 1–3, Theorem 4, Theorem 5 and Corollary 6 were checked by Claude (`ANS-030-claude-referee-of-ANS-027A.md`): correct. Lemma 3, the 2p part of Theorem 4, the step μ(pq) ≠ 3 of its pq part, and the unconditional statements "5 or 12 occurs infinitely often" and "5 or 16 occurs infinitely often" are machine-checked in Lean (`lean/Landing/LAdjoin.lean`); the Lemma 2 table for general pq is checked on paper only. **The general local models (numerical), the p²qr models, and the numerical sections have not been refereed.** The title line of the original carried the number of the request; it is corrected here. Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-027A — Local delivery mechanisms for A384336**

**Main target unresolved.** I have not excluded \(W_2\), and therefore have not proved that \(5\) occurs infinitely often.

**Proved, conditional on \(W_2\):** for all sufficiently large primes,
\[
\boxed{\mu(2p)=2,\qquad \mu(pq)\in\{2,6\}\quad(p\ne q).}
\]
Thus the three-visit branches in the earlier classifications can be eliminated. The mechanism is to multiply a fixed value by another, sufficiently large prime and examine its compulsory arrival from \(3\).

The same analysis proves
\[
\boxed{W_2\Longrightarrow 12\text{ and }16\text{ occur infinitely often}.}
\]

These are paper proofs, not new Lean formalizations. Complete small local tables, larger finite-state specifications, and computations through \(N=1{,}000{,}000\) follow. A surviving local history means that the stated local constraints do not exclude it; it does **not** mean that I have constructed a global sequence satisfying \(W_2\).

---

**Definitions and verified inputs.**

Use one-based indexing and write
\[
C_t(x)=\#\{i\le t:a(i)=x\},\qquad
\mu(x)=C_\infty(x),\qquad
U_t=C_t(3),\quad V_t=C_t(4),
\]
and
\[
S=3\mathbb N_{>0}\cup4\mathbb N_{>0}.
\]

The defining identity, for \(t\ge2\), is
\[
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1. \tag{1}
\]

The sequence-specific Lean statements inspected were:

| Fact | Exact Lean name | Location |
|---|---|---|
| Defining successor formula | `OMA.R_oeis_a384336_R1.successor_eq` | `lean/OMAReductions/R_oeis_a384336_R1.lean:52` |
| Odd-prime successor formula | `OMA.R_oeis_a384336_R1.prime_successor` | Same file, line 128 |
| Successor formula at \(4\) | `OMA.R_oeis_a384336_R1.four_successor` | Same file, line 142 |
| \(3\) emits every integer at least \(3\) | `FactorCounting.Lag.three_emits` | `lean/Landing/LA384336.lean:68` |
| \(4\) emits every integer at least \(5\) | `FactorCounting.Lag.four_emits` | Same file, line 72 |
| Every \(m\ge5\) occurs twice | `FactorCounting.Lag.a384336_twice` | Same file, line 95 |
| \(3,4\) recur | `FactorCounting.Lag.a384336_three_four_infinite` | Same file, line 107 |
| A minimal recurring divisor emits all sufficiently large integers | `FactorCounting.Lag.emitter_general` | `lean/Landing/LEmitter.lean:17` |

Only the recurrence of \(3,4\) is needed below as a nontrivial black-box fact about this sequence. The other properties used are rederived.

Directly computing the beginning gives
\[
1,2,1,1,2,4.
\]
Thereafter the three earlier ones ensure that every subsequent term is at least \(3\). Hence the lifetime counts of \(1,2\) are \(3,2\). Consequently:

- the \(j\)-th visit to an odd prime outputs \(j+2\);
- the \(j\)-th visit to \(4\) outputs \(j+4\);
- successive outputs of any fixed source strictly increase.

Let \(A(m)\) and \(B(m)\) denote the positions containing \(m\) delivered by \(3\) and \(4\), respectively. For \(m\ge5\), both exist, are distinct, and each stream is increasing in \(m\). Moreover,
\[
U_{A(m)}=m-2,\qquad V_{B(m)}=m-4. \tag{2}
\]

Throughout the conditional arguments, assume \(W_2\): \(5\) occurs finitely often.

---

**Lemma 1 — PROVED: the necessary finite-cutoff rules.**

All sufficiently large primes occur exactly twice, and every recurring value belongs to \(S\).

**Proof.** A third visit to an odd prime outputs \(5\). Distinct primes give distinct such positions. Therefore only finitely many primes can have three visits. Every prime at least \(5\) already receives the two distinct arrivals \(A(p),B(p)\).

If a recurring value \(x\notin S\) existed, choose a divisor \(e\mid x\), \(e\ge3\), minimal among its recurring divisors. All proper divisors of \(e\) have finite counts. After those counts stabilize, successive visits to \(e\) have consecutive, unbounded successors. Thus \(e\) emits every sufficiently large integer. Since \(e\ne3,4\), this supplies a third arrival to every sufficiently large prime, a contradiction. ∎

In particular, each **fixed** integer outside \(S\) eventually disappears. This never licenses replacing the entire tail by \(S\).

All bounded-output arguments below use the following legitimate convention: fix the finite set of forbidden outputs, wait past their last occurrences, and then choose prime parameters beyond every value in that finite prefix.

---

**Lemma 2 — PROVED: the initial small-family classifications.**

For sufficiently large distinct primes, the complete scalar tables are:

| Source | Lifetime multiplicity | Relevant proper-divisor counts at its successive visits | Successors |
|---|---:|---|---|
| \(2p\) | \(2\) | \(C(p)=(1,2)\) | \(6,8\) |
| \(2p\) | \(3\) | \(C(p)=(1,2,2)\) | \(6,8,9\) |
| \(p^2\) | \(2\) | \(C(p)=(1,2)\) | \(4,6\) |
| \(p^2\) | \(4\) | \(C(p)=(0,0,1,2)\) | \(3,4,6,8\) |
| \(p^2\) | \(5\) | \(C(p)=(0,0,1,2,2)\) | \(3,4,6,8,9\) |
| \(pq\) | \(2\) | \(C(p)+C(q)=(3,4)\) | \(6,8\) |
| \(pq\) | \(3\) | \((0,2,4)\) | \(3,6,9\) |
| \(pq\) | \(3\) | \((0,4,4)\) | \(3,8,9\) |
| \(pq\) | \(3\) | \((1,2,4)\) | \(4,6,9\) |
| \(pq\) | \(3\) | \((1,4,4)\) | \(4,8,9\) |
| \(pq\) | \(3\) | \((3,4,4)\) | \(6,8,9\) |
| \(pq\) | \(6\) | \((0,0,1,2,2,4)\) | \(3,4,6,8,9,12\) |

These recover the tables in ANS-007, lines 136–140 and 163–176, by the following argument.

At visit \(j\), the respective successor formulas are
\[
4+j+C(p),\qquad
2+j+C(p),\qquad
2+j+C(p)+C(q). \tag{3}
\]

For \(2p\), the first output is \(5,6,\) or \(7\), forcing \(C(p)=1\). The second then forces \(C(p)=2\). A third outputs \(9\), and a fourth would output \(10\).

For \(p^2\), both compulsory emitter arrivals follow an arrival to \(p\). Thus at least two entries of the count array are positive, and some entry equals \(2\). Formula (3), excluding \(5,7,10\), gives exactly the three displayed square arrays.

For \(pq\), put \(s_j=C(p)+C(q)\). These counts are nondecreasing in \([0,4]\), at least two entries are at least \(2\), and some entry equals \(4\). Let \(h\) be the first entry equal to \(4\). The forbidden outputs \(7,10,11\) exclude \(h=1,4,5\). If \(h\ge7\), the allowed outputs force
\[
s_3\ge1,\quad s_4\ge2,\quad s_5\ge2,\quad s_6\le1,
\]
which is impossible. Thus \(h=2,3,\) or \(6\); checking these three cases gives exactly the seven semiprime arrays above. ∎

A consequence needed later is particularly simple:

> Fix a sufficiently large prime \(p\). For every sufficiently large prime \(q\), all visits to \(pq\) occur after the last visit to \(p\). Hence only the arrays \((3,4)\), \((3,4,4)\) remain. In either case, \(pq\) is visited exactly once between the two visits to \(q\), and never before the first visit to \(q\).

---

**Lemma 3 — PROVED: separation of the two mandatory delivery streams.**

Under \(W_2\),
\[
V_N=o(U_N). \tag{4}
\]
Consequently, for each fixed positive integer \(k\), sufficiently large primes \(q\) satisfy
\[
A(kq)<B(q). \tag{5}
\]
Also \(A(m)<B(m)\) for all sufficiently large \(m\).

This lemma supplies temporal ordering only; it does not continue the failed harmonic/Dirichlet-series programme.

**Proof.** Write \(U=U_N,\ V=V_N,\ W=C_N(6)\).

Every sufficiently large prime \(p\le V\) has appeared by time \(N\), and its first visit has supplied a \(3\). Thus
\[
\pi(V)\le U+O(1). \tag{6}
\]

At the \(j\)-th visit to \(6\), the output is
\[
4+j+U_t.
\]
Between consecutive visits, the number of skipped integers equals the intervening increase of \(U_t\). No sufficiently large prime can be output by \(6\), since its two arrivals are already supplied by \(3,4\). The last output is at least \(W\), so
\[
\pi(W)\le U+O(1). \tag{7}
\]

The elementary Chebyshev bounds therefore give
\[
V+W=O(U\log(U+2)). \tag{8}
\]

For completeness, these prime-counting bounds need no sequence-specific assumption. If
\[
\vartheta(x)=\sum_{p\le x}\log p,\qquad
\psi(x)=\sum_{p^a\le x}\log p,
\]
then primes in \((n,2n]\) divide \(\binom{2n}{n}\), yielding
\(\vartheta(2n)-\vartheta(n)\le2n\log2\), and dyadic summation gives
\(\vartheta(x)=O(x)\). Conversely,
\[
\log\binom{2n}{n}\ge2n\log2-\log(2n+1),
\]
while each prime-power contribution to its valuation is at most one, so
\(\psi(2n)\ge\log\binom{2n}{n}\).
Since
\[
\psi(x)-\vartheta(x)=O(\sqrt{x}\log^2x)=o(x),
\]
we obtain \(\vartheta(x)\asymp x\), hence
\[
\pi(x)\asymp x/\log x.
\]

Now set \(L=\min(U,V)\). Both visits to every sufficiently large prime \(p\le L\) have occurred by time \(N\). For any two distinct such primes, the first visit to \(pq\) must precede the later prime-completion time: otherwise it outputs \(7\). Its successor is \(3,4,\) or \(6\). Distinct products supply distinct positions, giving
\[
\binom{\pi(L)-O(1)}2\le U+V+W.
\]
Together with (8),
\[
\frac{L^2}{\log^2L}=O(U\log U). \tag{9}
\]

If \(V\ge U\) along an unbounded sequence of times, (9) would imply \(U=O(\log^3U)\), impossible. Eventually \(V<U\), and
\[
V=O\!\left(\sqrt U\,\log^{3/2}U\right)=o(U).
\]

At \(B(q)\), \(V=q-4\); therefore \(U/q\to\infty\). The \(3\)-stream has already passed every fixed multiple \(kq\), proving (5). The same argument with \(m\) in place of \(q\) proves \(A(m)<B(m)\). ∎

---

**Theorem 4 — PROVED: adjoining a prime eliminates the three-visit branches.**

For all sufficiently large primes,
\[
\boxed{\mu(2p)=2,\qquad \mu(pq)\in\{2,6\}\quad(p\ne q).} \tag{10}
\]

**Proof for \(2p\).** Fix a sufficiently large prime \(p\), and suppose \(\mu(2p)=3\). Choose another prime \(q\) so large that:

1. every visit to \(2pq\) follows the last visits to \(p,2p\);
2. all relevant bounded forbidden outputs have disappeared;
3. \(A(2pq)<B(q)\), by Lemma 3.

At the \(j\)-th visit to \(2pq\), its successor is
\[
9+j+D,\qquad
D=C(q)+C(2q)+C(pq). \tag{11}
\]
Here the constant \(9\) is
\[
C(1)+C(2)+\mu(p)+\mu(2p)-1=3+2+2+3-1.
\]

Before the first visit to \(q\), all three terms in \(D\) are zero. Between the two visits to \(q\), each of \(2q,pq\) can have at most one visit, by Lemma 2. Thus \(D\le3\) before \(B(q)\).

At the compulsory arrival \(A(2pq)\), the \(3\)-stream has already supplied \(q,2q,pq\). Since this occurs before \(B(q)\),
\[
D=3. \tag{12}
\]

But a first visit before \(B(q)\) has output \(10+D\), with \(0\le D\le3\). The only allowed value is \(12\), requiring \(D=2\). After such a visit, a second visit before \(B(q)\) would output \(11+D\in\{13,14\}\), both forbidden.

Therefore the compulsory visit with \(D=3\) can be neither the first nor a later visit. Contradiction.

**Proof for \(pq\).** Fix sufficiently large distinct \(p,q\), and suppose \(\mu(pq)=3\). Adjoin a sufficiently large prime \(r\), after all visits to \(p,q,pq\). The successor at visit \(j\) to \(pqr\) is
\[
9+j+C(r)+C(pr)+C(qr).
\]
Before \(B(r)\), the three variable counts are at most one each, and at \(A(pqr)<B(r)\) they are all one. The identical \(12/13/14\) obstruction applies.

Removing the three-visit rows from Lemma 2 proves (10). ∎

This argument uses a compulsory delivery at a specific divisor state. Merely requiring two eventual visits would miss the contradiction.

Two useful consequences are:

- \(2p\) is delivered exactly by \(A(2p),B(2p)\), with outputs \(6,8\).
- For each fixed sufficiently large prime \(p\), every sufficiently large prime \(q\) has \(\mu(pq)=2\), again with outputs \(6,8\). The six-visit array is impossible once all visits occur after \(p\) has finished.

In particular,
\[
A(p)<A(2p)<B(p)<B(2p). \tag{13}
\]

---

**Theorem 5 — PROVED: complete tables when a further prime is sufficiently large.**

In the following tables, a subscript \(A\) or \(B\) identifies the compulsory delivery from \(3\) or \(4\). A subscript \(E\) identifies an additional delivery. Entries are the **successors** of the source being visited, not its predecessors.

The quantifier is important: the displayed fixed parameters are chosen first, and the final prime tends to infinity.

| Source and fixed parameters | Complete locally admissible successor histories |
|---|---|
| \(2pq\), fixed sufficiently large \(p\), \(q\) sufficiently large | \(12_A,16_B\) |
| Same | \(12_A,15_E,16_E,18_B\) |
| \(pqr\), fixed sufficiently large \(p,q\), \(\mu(pq)=2\), \(r\) sufficiently large | \(12_A,16_B\) |
| Same | \(12_A,15_E,16_E,18_B\) |
| \(pqr\), fixed sufficiently large \(p,q\), \(\mu(pq)=6\), \(r\) sufficiently large | \(16_A,20_B\) |
| Same | \(16_A,20_B,21_E\) |
| Same | \(16_A,20_E,21_B\) |
| Same | \(16_A,18_E,21_B\) |
| Same | \(15_E,16_E,18_A,20_E,21_E,24_B\) |

For a fixed sufficiently large prime \(p\), adjoining a sufficiently large prime \(q\) to its square gives:

| \(\mu(p^2)\) | Complete locally admissible histories of \(p^2q\) |
|---:|---|
| \(2\) | \(9_A,12_B\) |
| \(4\) | \(9_E,12_A,15_B\) |
| \(4\) | \(9_E,12_A,15_B,16_E\) |
| \(4\) | \(9_E,12_A,15_E,16_B\) |
| \(5\) | \(12_A,15_B\) |
| \(5\) | \(12_A,15_B,16_E\) |
| \(5\) | \(12_A,15_E,16_B\) |

Thus, in these parameter regimes,
\[
\begin{aligned}
\mu(2pq)&\in\{2,4\},\\
\mu(pqr)&\in\{2,4\} &&\text{if }\mu(pq)=2,\\
\mu(pqr)&\in\{2,3,6\} &&\text{if }\mu(pq)=6,\\
\mu(p^2q)&=2 &&\text{if }\mu(p^2)=2,\\
\mu(p^2q)&\in\{3,4\} &&\text{if }\mu(p^2)=4,\\
\mu(p^2q)&\in\{2,3\} &&\text{if }\mu(p^2)=5.
\end{aligned} \tag{14}
\]

**Proof and completeness of the tables.** All fixed-divisor counts have stabilized. Every variable proper divisor in these tables occurs exactly twice. Their \(A\)-arrivals all precede the first \(B\)-arrival, by Lemma 3.

Let \(k\) be the number of variable proper divisors and let \(D\) be their total current count. Their arrivals increase \(D\) successively through
\[
0,1,\ldots,k,\ldots,2k.
\]
The target's compulsory \(A\)-arrival occurs at \(D=k\), before \(D\) advances further; its compulsory \(B\)-arrival occurs at \(D=2k\). The target's \(j\)-th output is \(b+j+D\), with:

| Family | \(b\) | \(k\) |
|---|---:|---:|
| \(2pq\), or \(pqr\) with \(\mu(pq)=2\) | \(8\) | \(3\) |
| \(pqr\) with \(\mu(pq)=6\) | \(12\) | \(3\) |
| \(p^2q\), \(\mu(p^2)=2\) | \(6\) | \(2\) |
| \(p^2q\), \(\mu(p^2)=4\) | \(8\) | \(2\) |
| \(p^2q\), \(\mu(p^2)=5\) | \(9\) | \(2\) |

This gives a finite exhaustive calculation.

For example, \(b=8,k=3\) forces the first visit to be \(12_A\), with \(D=3\). The second output can be \(16\) at \(D=6\), completing the two-visit history, or \(15\) at \(D=5\). In the latter case a third visit must output \(16\) at \(D=5\), and the compulsory \(B\)-arrival then outputs \(18\) at \(D=6\). No further visit is possible.

For \(b=12,k=3\), the first visit is either \(16_A\) at \(D=3\), or \(15_E\) at \(D=2\). The latter forces
\[
15_E,16_E,18_A,20_E,21_E,24_B.
\]
Starting with \(16_A\), the second visit is either \(18_E\) at \(D=4\), forcing \(21_B\), or \(20\) at \(D=6\), allowing precisely the three displayed placements of \(B\).

For \(k=2\), substitution similarly forces the displayed square-product rows. In particular, \(b=8\) requires an initial \(9_E\) at \(D=0\), while \(b=9\) requires \(12_A\) at \(D=2\).

There is no unexamined arbitrarily long continuation: \(S\) contains no three consecutive integers. For a fixed value of \(D\), at most two target visits are possible. Since \(D\) has only \(2k+1\) possible values, every history has length at most \(2(2k+1)\). ∎

**Why these tables do not give a contradiction.** Every row includes both compulsory deliveries. Extra deliveries, where present, have not been excluded by a bound on their possible suppliers. Every displayed successor belongs to \(S\); none produces \(5\) or a third visit to a large prime.

---

**Corollary 6 — PROVED: \(12\) and \(16\) recur under \(W_2\).**

Fix a sufficiently large prime \(p\), and vary \(q\) through sufficiently large primes. Both possible histories of \(2pq\) contain \(12\) and \(16\). Distinct \(q\) give distinct source values and therefore distinct successor positions. Hence both values occur infinitely often. ∎

This strengthens the list of forced recurring values, but both are already multiples of known emitters. It does not create an additional emitter.

---

**General \(2pq,p^2q,pqr\): complete finite local models, with numerical enumeration.**

The preceding short tables use separated parameters. For unrestricted relative sizes, I also enumerated finite local models retaining:

1. all relevant proper-divisor visits;
2. the two compulsory emitter streams, in increasing numerical order;
3. \(A(x)<B(x)\);
4. the proved prime, square, and semiprime multiplicity restrictions;
5. exclusion of every bounded successor outside \(S\).

These are relaxations of \(W_2\). In particular, they do not enforce every temporal consequence of \(V=o(U)\), nor do they construct suppliers for additional arrivals.

Here is an exact specification of the complete transition tables, so the reported languages are not defined merely by examples.

Let \(x_1<\cdots<x_n\) be the listed divisor nodes, with \(x_n\) the target. A state is
\[
(c_1,\ldots,c_n;\alpha,\beta),
\]
where the counts record visits so far and \(\alpha,\beta\) record the completed initial portions of the \(A,B\) streams. Initially all entries are zero.

A visit to node \(x_i\) increments \(c_i\) and emits
\[
y=b_i+1+\sum_{\substack{j\\x_j\mid x_i}}c_j,\qquad
b_i=\begin{cases}2,&x_i\text{ odd},\\4,&x_i\text{ even},\end{cases} \tag{15}
\]
where the sum uses the counts before the increment. The transition is allowed only if \(y\in S\). It may be labelled:

- \(A\), only at the next unfinished \(A\)-node;
- \(B\), only at the next unfinished \(B\)-node whose \(A\)-arrival is complete;
- \(E\), only for a composite node.

A terminal state has completed both streams and has the stipulated lifetime counts at all proper nodes. Each target transition contributes its emitted \(y\) and label to the output word. This specifies every word in the local model.

Proper-node lifetime sets are:
\[
\mu(p)=2,\quad
\mu(2p)=2,\quad
\mu(p^2)\in\{2,4,5\},\quad
\mu(pq)\in\{2,6\}. \tag{16}
\]
If the total proper-divisor count is at most \(M\), the target count is capped at \(2(M+1)\), by the same consecutive-integer argument used above. The caps are \(30,32,50\) for \(2pq,p^2q,pqr\), respectively. All relevant outputs lie below \(100\), so one fixed finite cutoff suffices.

**Numerical exhaustive enumeration:**

| Template and ordering | Reachable states | Terminal count profiles | Target multiplicities surviving the local model |
|---|---:|---:|---|
| \(2pq,\ p<q<2p\) | 1,044 | 13 | \(2,3,4,6,7,9,10,12,14,15\) |
| \(2pq,\ 2p<q\) | 1,037 | 13 | Same |
| \(p^2q,\ q<p\) | 2,940 | 52 | Every integer from \(2\) through \(17\) |
| \(p^2q,\ p<q<p^2\) | 3,347 | 52 | Same |
| \(p^2q,\ p^2<q\) | 3,016 | 52 | Same |
| \(pqr,\ p<q<r<pq\) | 44,039 | 62 | \(2,\ldots,20,22,23,25,26\) |
| \(pqr,\ p<q<pq<r\) | 38,233 | 62 | Same |

Here “terminal count profiles” counts distinct final count vectors, not distinct output words. The transition specification (15)–(16), rather than the multiplicity column alone, describes the complete local histories.

**Exact obstruction to concluding more:** these models are nonempty, and the short separated-parameter histories already exhibit their essential escape: both compulsory arrivals can be accommodated, sometimes with extra arrivals between them. Global extendibility of the surviving histories remains unresolved.

---

**A further multiplication of exceptional squares.**

I also examined \(p^2qr\), with \(p\) fixed, then \(q\) sufficiently large, then \(r\) sufficiently large. Write
\[
s=\mu(p^2)\in\{4,5\},\qquad h=\mu(p^2q).
\]

The complete local model has variable nodes
\[
r,\ pr,\ p^2r,\ qr,\ pqr,\ p^2qr,
\]
in that numerical order, taking \(q>p^2\). Its output offsets are
\[
(2,4,4+s,4,8,8+s+h). \tag{17}
\]
At each visit, add to the corresponding offset the current inclusive counts of all variable divisors of that node. Require the entire \(A\)-stream before the first \(B\)-arrival, and allow additional visits as in (15).

The proper-node terminal counts are
\[
\begin{array}{c|ccccc}
 &r&pr&p^2r&qr&pqr\\ \hline
s=4&2&2&3\text{ or }4&2&2\text{ or }4\\
s=5&2&2&2\text{ or }3&2&2\text{ or }4.
\end{array}
\]
Together with (17), these rules specify the complete finite local languages.

**Numerical enumeration:**

| \(s\) | \(h\) | Distinct target output words | Possible word lengths | One shortest surviving word |
|---:|---:|---:|---|---|
| \(4\) | \(3\) | 466 | \(4,\ldots,16\) | \(16_E,18_E,24_A,30_B\) |
| \(4\) | \(4\) | 313 | \(3,\ldots,15\) | \(18_E,24_A,30_B\) |
| \(5\) | \(2\) | 267 | \(2,\ldots,12\) | \(21_A,27_B\) |
| \(5\) | \(3\) | 153 | \(4,\ldots,11\) | \(18_E,20_E,24_A,30_B\) |

Thus another multiplication does not eliminate either exceptional-square multiplicity in this local model. The complete word lists are retained in the computational output; the finite rules above specify them independently of that file.

---

**The families \(3p,4p,6p,9p,12p\): exact parameterized tables.**

These differ fundamentally from the preceding finite-state examples: they have recurring proper divisors, so their first outputs are not confined to a fixed finite set.

Put
\[
W=C_t(6),\quad Z=C_t(9),\quad T=C_t(12),\qquad H_k=C_t(kp).
\]
At the \(j\)-th visit to the indicated source, the complete divisor formulas are:

| Source | Exact successor |
|---|---|
| \(3p\) | \(2+j+U+C_t(p)\) |
| \(4p\) | \(4+j+V+C_t(p)+C_t(2p)\) |
| \(6p\) | \(4+j+U+W+C_t(p)+C_t(2p)+H_3\) |
| \(9p\) | \(2+j+U+Z+C_t(p)+H_3\) |
| \(12p\) | \(4+j+U+V+W+T+C_t(p)+C_t(2p)+H_3+H_4+H_6\) |

For first, second, and third visits, substitute \(j=1,2,3\). No terms in these divisor sums are omitted.

By (13), the finite prime-state part has exactly five phases:

| Time interval | \(C_t(p)\) | \(C_t(2p)\) | Their sum |
|---|---:|---:|---:|
| Before \(A(p)\) | 0 | 0 | 0 |
| From \(A(p)\) to before \(A(2p)\) | 1 | 0 | 1 |
| From \(A(2p)\) to before \(B(p)\) | 1 | 1 | 2 |
| From \(B(p)\) to before \(B(2p)\) | 2 | 1 | 3 |
| After \(B(2p)\) | 2 | 2 | 4 |

This is an exhaustive parameterized local table. The remaining parameters are the nondecreasing counters in the first table; their global trajectories have not been classified.

For example, at \(A(3p)\),
\[
U=3p-2,\qquad C(p)=1,
\]
so if this arrival is visit \(j\) to \(3p\), its successor is
\[
3p+j+1. \tag{18}
\]
If \(j=1\), the output is \(3p+2\), which lies outside \(S\). This is **not** a contradiction: the output changes with \(p\). Finiteness of each fixed value outside \(S\) does not forbid infinitely many distinct such values. If \(3p+2\) is a sufficiently large prime, this particular history is excluded, but no argument here turns that exclusion into an impossible delivery demand.

Likewise, at \(A(4p)\) the successor is
\[
V+j+6,
\]
and at \(B(4p)\) it is
\[
4p+j+4.
\]
These outputs also vary with unbounded counters or with \(p\).

**Why these families remain unresolved:** the compulsory deliveries \(A(kp),B(kp)\) already guarantee two visits. Their unbounded divisor counters prevent the finite forbidden-output argument from closing. Treating these tables as finite automata by freezing \(U,V,W,Z,T\) would discard actual possibilities.

---

**Delivery chains, double counting, and residues.**

The answer to “who supplies the second \(pq\)?” is now sharper:

- If \(\mu(pq)=2\), its two visits are exactly \(A(pq),B(pq)\), with successors \(6,8\).
- If \(\mu(pq)=6\), its second visit occurs while both primes remain unseen, and outputs \(4\). Both of its first two visits are additional deliveries.

For the second case, neither of the first two visits can come from \(3\) or \(4\): each emitter would already have delivered both smaller prime factors. Its full successor list is
\[
3,4,6,8,9,12.
\]
The compulsory \(B(pq)\) is the sixth visit; \(A(pq)\) is the fourth or fifth. Thus this branch needs four additional deliveries. That is a concrete demand, but I have not bounded its suppliers sufficiently to contradict it.

For any additional arrival
\[
y=a(t-1)\longrightarrow x=a(t),
\]
the exact requirement is
\[
\sum_{d\mid y}C_{t-1}(d)=x+1. \tag{19}
\]
It is not a requirement that \(C_{t-1}(y)=x+1\).

After a further fixed cutoff, an additional supplier of a large target must be a composite other than \(4\): ordinary primes only output \(3,4\), exceptional primes have finished, and deliveries from \(3,4\) are already labelled \(A,B\). Formula (19) leaves a growing collection of possible composite suppliers. Pointwise finiteness of some suppliers gives no aggregate capacity bound for that collection.

For fixed \(K\), the targets \(kp\), \(1\le k\le K\), already have the two mandatory arrivals
\[
A(kp),B(kp).
\]
Their existence alone therefore produces no delivery deficit. A successful double count must additionally exclude enough compulsory divisor states, or bound the extra composite suppliers. Theorem 4 accomplishes the former for two specific branches.

The parity calculation also remains incomplete. For successive visits \(t_j,t_{j+1}\) to a source \(x\), its successors satisfy
\[
a(t_{j+1}+1)-a(t_j+1)
=
1+\sum_{\substack{d\mid x\\3\le d<x}}
\bigl(C_{t_{j+1}}(d)-C_{t_j}(d)\bigr). \tag{20}
\]
Thus parity or residue changes depend on intervening proper-divisor visits. I found no conserved or monotone potential that controls these increments globally. This is an unresolved search outcome, not a proof that such a potential cannot exist.

---

**Numerical results on the actual sequence — \(N=1{,}000{,}000\).**

I generated the first \(1{,}000{,}001\) terms, using the extra term to record successors of every visit through \(N\).

Validation performed:

| Check | Executed result |
|---|---|
| Independent direct computation from the defining eligible indices | First 2,000 terms agree |
| Independent divisor-sum verification | All 999,999 transitions with \(2\le t\le N\) agree |
| Defining bound \(a(t+1)\le t-1\) | Verified during generation |
| Maximum value through \(N\) | \(63{,}231\) |
| \(C_N(1),C_N(2)\) | \(3,2\) |
| \(C_N(3),C_N(4),C_N(5),C_N(6)\) | \(3455,2805,2546,2419\) |
| \(C_N(12),C_N(16)\) | \(1932,1722\) |
| \(a(N+1)\) | \(8192\) |

In the family statistics below, all prime parameters are at least \(5\), and distinct where indicated. “At least \(j\) visits” refers only to this computed prefix.

| Family | Distinct values visited | At least 2 visits | At least 3 visits | Range of first successors | Example: first three successors |
|---|---:|---:|---:|---|---|
| \(2p\) | 1,839 | 1,515 | 1,333 | \(5\)–\(38\) | \(10:\ 9,10,11\) |
| \(p^2\) | 37 | 33 | 32 | \(13\)–\(439\) | \(25:\ 13,14,16\) |
| \(pq\) | 4,759 | 3,758 | 3,273 | \(22\)–\(2622\) | \(35:\ 27,31,36\) |
| \(p^2q\) | 505 | 421 | 372 | \(90\)–\(4176\) | \(175:\ 90,126,151\) |
| \(pqr\) | 1,492 | 1,144 | 951 | \(227\)–\(6436\) | \(385:\ 236,281,323\) |
| \(2pq\) | 2,363 | 1,880 | 1,637 | \(71\)–\(4806\) | \(70:\ 76,78,92\) |
| \(3p\) | 1,295 | 1,060 | 928 | \(12\)–\(3485\) | \(15:\ 14,20,24\) |
| \(4p\) | 992 | 823 | 716 | \(18\)–\(2847\) | \(20:\ 23,28,29\) |
| \(6p\) | 733 | 582 | 511 | \(37\)–\(5988\) | \(30:\ 57,60,69\) |
| \(9p\) | 501 | 411 | 368 | \(51\)–\(5722\) | \(45:\ 51,59,66\) |
| \(12p\) | 387 | 324 | 286 | \(76\)–\(10844\) | \(60:\ 76,78,94\) |

Among these observed families, every first and second visit had predecessor different from \(3,4\). Among third visits, exactly one had predecessor \(4\), and none had predecessor \(3\). This directly illustrates why compulsory emitter arrivals must not automatically be identified with the first two visits.

For \(2p\), 62 observed first visits produced \(5\). This is finite-prefix evidence only: the conditional proofs concern an unspecified sufficiently large cutoff.

The actual prefix is not a simulation of \(W_2\), and these finite data neither establish nor refute that hypothesis.

---

**Computational artifacts and verification limits.**

Programs (not included here): `sequence.cpp` (sequence generation and independent direct-prefix check), `analyze_sequence.py`, `numerical_results.json`, `local_automaton.py`, `local_automaton_results.json`, `check_tables.py` (independent scalar enumeration), `general_templates.py` and its results.

The independent scalar enumeration agreed with all eight small divisor-lattice cases, including both empty three-visit cases. It also recovered exactly the three square arrays and seven original semiprime arrays.

The stored binary contains \(1{,}000{,}001\) unsigned 32-bit terms. Its SHA-256 is
```text
9f4471d29cfea10faad01a3ad5154decfb9c5dfa4dac9f04f1c0cc778ef2f95c
```

---

**Prior-work search.**

On **2026-12-06 JST**, I searched:

- `"A384336" "infinitely"`;
- `site:arxiv.org "A384336"`;
- `site:github.com/the-omega-institute/trureturing "A384336"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`.

The returned [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the full recurrence assertion as conjectural. The targeted searches surfaced no matching proof of the conclusions developed here. This was a limited indexed search, not an exhaustive repository audit; no priority claim is made. The recorded completion audit time was **2026-12-06 10:25:30 JST**, read from `TZ=Asia/Tokyo date`.

| Claim | Status |
|---|---|
| \(W_2\Rightarrow\mu(2p)=2\) for all sufficiently large primes | **PROVED** |
| \(W_2\Rightarrow\mu(pq)\in\{2,6\}\) for sufficiently large distinct primes | **PROVED** |
| The separated-parameter tables above exhaust the stated local constraints | **PROVED** |
| \(W_2\Rightarrow12,16\) recur | **PROVED** |
| Larger finite local-model counts | **NUMERICAL**, with complete transition specifications and executed ranges |
| Actual-sequence family statistics through \(10^6\) terms | **NUMERICAL** |
| Every surviving local history extends to a global \(W_2\) sequence | **NOT PROVED** |
| A global bound on additional composite suppliers | **UNRESOLVED** |
| \(W_2\) is impossible; \(5\) occurs infinitely often | **UNRESOLVED** |
