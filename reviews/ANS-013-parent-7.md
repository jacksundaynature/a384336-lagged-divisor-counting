> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its unconditional parts (§2, §8) and its
> conditional parts (§3–§7) were checked by Claude (`ANS-014-claude-referee-of-ANS-013-010.md`): correct.
> Proposition 1 is machine-checked in Lean (`prime_crossing`, `lean/Landing/PCross.lean`). Line references to the
> request and to earlier reports refer to their first versions. References to the request are replaced by short
> descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# A124056: the obstruction at 7 and a stronger counting framework

**Status:** I do not prove that 7 occurs infinitely often. The established unconditional range remains
\[
\boxed{3\le m\le6.}
\]

The following statements are proved below:

1. **Without any saturation assumption**, every fixed value’s occurrence count is bounded by the count of 3 times a fixed power of its logarithm.
2. Under \(W_4\), the number of sufficiently large primes whose **final occurrence has already happened** is
   \[
   O\!\left(\sqrt{D_N(3)}\log(D_N(3)+2)\right).
   \]
3. If \(W_4\) is saturated by \(\{3,4,5,e\}\), then the fourth emitter necessarily satisfies
   \[
   \boxed{D_N(e)=O\!\left(\sqrt{D_N(3)}\log^4(D_N(3)+2)\right).}
   \]
   Thus a lower bound exceeding this scale would settle the saturated case.
4. Full recurrence is equivalent to the recurring values having upper natural density \(1\). Moreover,
   \[
   \mu(7)<\infty\quad\Longrightarrow\quad
   \overline d(\mathcal R)\le\frac7{11}.
   \]

These results remove saturation from the **fixed-value upper-bound argument**. They do not supply the missing lower bound on prime-completion rates.

## 1. Definitions and established inputs

Let
\[
F(0)=1,\qquad
F(n+1)=\#\{0\le j\le n:F(j)\mid F(n)\}.
\]
Write
\[
D_N(x)=\#\{0\le n\le N:F(n)=x\},
\qquad
\mu(x)=\lim_{N\to\infty}D_N(x).
\]
A value is recurring when \(\mu(x)=\infty\); let \(\mathcal R\) denote the recurring values.

An **emitter** is a recurring value all of whose proper divisors are nonrecurring. Let \(\mathcal E\) denote the emitter set.

I use the established recurrence of \(3,4,5,6\) stated in the request. Their earlier proofs are not reproved here.

The defining recurrence gives
\[
F(n+1)=\sum_{d\mid F(n)}D_n(d). \tag{1}
\]
Also,
\[
F(n)\le n\qquad(n\ge1), \tag{2}
\]
because \(F(n)\) counts a subset of the \(n\) indices \(0,\ldots,n-1\). This supplies the missing justification for ANS-011, equation (2).

The initial terms are \(1,1,2,3\). Thereafter every successor is at least 3: the two occurrences of 1 and the current term already contribute three indices. Hence
\[
\mu(1)=2,\qquad \mu(2)=1.
\]
Consequently, the \(k\)-th occurrence of an odd prime outputs \(k+2\), and the \(k\)-th occurrence of 4 outputs \(k+3\).

In particular,
\[
\{3,4,5\}\subseteq\mathcal E.
\]

An emitter \(e\), after its proper-divisor counts stabilize, outputs
\[
D_n(e)+c_e,
\qquad
c_e=\sum_{\substack{d\mid e\\d<e}}\mu(d).
\]
It therefore supplies every sufficiently large integer once.

Define
\[
W_r:\quad \exists Q\ \forall\text{ primes }p>Q,\quad \mu(p)\le r.
\]
If \(7\) is nonrecurring, its last occurrence and (2) show that
\[
W_4 \tag{3}
\]
holds: a fifth occurrence of a sufficiently large prime would output 7.

Throughout, set
\[
U_N=D_N(3),\qquad \ell_N=\log(U_N+2).
\]
Since 3 recurs, \(U_N\to\infty\). All asymptotic constants are independent of \(N\).

## 2. An unconditional replacement for the saturated crossing inequality

### Proposition 1 — PROVED

For every positive integer \(x\), put
\[
A_N(x)=\sum_{d\mid x}D_N(d).
\]
Then
\[
\boxed{
\pi(A_N(x))
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)+D_{N+2}(3).
} \tag{4}
\]

This requires neither \(W_r\) nor saturation.

**Proof.** Start with \(A_{-1}(x)=0\). The counter \(A_N(x)\) increases by one exactly at occurrences of divisors of \(x\).

Each prime \(p\le A_N(x)\) is therefore crossed at a unique increment. If the increment is caused by a proper divisor of \(x\), charge it to that occurrence. There are at most
\[
\sum_{\substack{d\mid x\\d<x}}D_N(d)
\]
such charges.

Otherwise the increment occurs at a time \(t\le N\) with \(F(t)=x\). Equation (1) gives
\[
F(t+1)=A_t(x)=p.
\]
Thus \(p\) has appeared by time \(N+1\). Its first occurrence outputs 3 by time \(N+2\). This is true also for \(p=2\).

Different crossed primes have different first-occurrence successor positions, so these charges are injective into occurrences of 3 through \(N+2\). Adding the two kinds of charges proves (4). ∎

The extra \(D_{N+2}(3)\) term replaces the prohibition on nonemitter prime outputs used in ANS-011, equation (26).

### Corollary 2 — PROVED

For each fixed \(x\), there is an integer \(k_x\ge0\) such that
\[
\boxed{D_N(x)=O_x(U_N\ell_N^{k_x}).} \tag{5}
\]

In particular,
\[
\begin{aligned}
D_N(4),D_N(5),D_N(6),D_N(7),D_N(9)
   &=O(U_N\ell_N),\\
D_N(8),D_N(10)&=O(U_N\ell_N^2).
\end{aligned} \tag{6}
\]
Therefore
\[
\boxed{\sum_{x=3}^{10}D_N(x)=O(U_N\ell_N^2).} \tag{7}
\]

**Proof.** The elementary Chebyshev lower bound implies the inversion rule
\[
\pi(y)\le H
\quad\Longrightarrow\quad
y=O((H+1)\log(H+2)).
\]
Since \(D_N(x)\le A_N(x)\), equation (4) gives
\[
D_N(x)
=
O\!\left[
\left(U_N+1+\sum_{\substack{d\mid x\\d<x}}D_N(d)\right)
\log\left(U_N+2+\sum_{\substack{d\mid x\\d<x}}D_N(d)\right)
\right]. \tag{8}
\]

Induct on \(x\). The counts of 1 and 2 are constant, and the count of 3 is \(U_N\). Every proper divisor is smaller than \(x\), so (8) proves (5).

For (6), the proper-divisor sums for \(4,5,6,7,9\) are \(O(U_N+1)\). For 8 and 10 they are respectively
\[
3+D_N(4),\qquad 3+D_N(5),
\]
which are \(O(U_N\ell_N)\). Apply (8) again. ∎

**Consequence for the proposed proof strategy:** the unsaturated case does not prevent the fixed finite collection of successor counts from being bounded. What remains missing is a sufficiently large collection of primes that have completed all their visits.

## 3. The complete emitter case split under finite recurrence of 7

### Proposition 3 — PROVED

Assume \(\mu(7)<\infty\). Then exactly one of the following holds:

1. \(\mathcal E=\{3,4,5\}\);
2. \(\mathcal E=\{3,4,5,e\}\) for one additional emitter \(e\).

In the second case,
\[
e\ge11,\qquad 3\nmid e,\quad 4\nmid e,\quad 5\nmid e. \tag{9}
\]
Every sufficiently large prime then occurs exactly four times, once from each emitter.

**Proof.** Five emitters would supply five occurrences of every sufficiently large prime, contradicting \(W_4\). The known three emitters therefore leave at most one additional emitter.

An additional emitter cannot be divisible by 3, 4 or 5, since those are recurring proper divisors. The values below 11 are excluded by this observation, the known finite counts of 1 and 2, and the assumption that 7 is nonrecurring.

With four emitters, their four supplied occurrences exhaust the prime budget. ∎

Composite candidates are not limited to \(49,77,121,\ldots\). For example, **14** would be an emitter if it recurred under the present hypothesis, since its proper divisors \(1,2,7\) would all be nonrecurring. The same reasoning applies to 22 if 11 is nonrecurring.

Thus “11 does not recur” does **not** by itself imply the unsaturated case. The request correctly adds “and no other fourth emitter exists.”

### The forbidden value is available in every saturated \(W_4\) case

If \(e=11\), then 13 is nonrecurring, since otherwise it would be a fifth emitter.

If \(e\ne11\), then 11 is nonrecurring.

Hence the later-visit argument always has an appropriate forbidden value:

| Fourth emitter | Forbidden value | Visit of \(pq\) used |
|---|---:|---:|
| \(e=11\) | \(13=2+4+4+3\) | Third |
| \(e\ne11\) | \(11=2+4+4+1\) | First |

For the target 7, identifying a forbidden value is therefore **not** the remaining saturated-case obstacle.

## 4. A bound on completed primes, including the unsaturated case

A prime \(p\) is **completed by time \(N\)** if its total multiplicity is finite and
\[
D_N(p)=\mu(p).
\]
This definition refers to the infinite sequence; completion cannot generally be certified from a finite prefix.

### Theorem 4 — PROVED

Assume \(W_4\). There is a fixed \(Q\) such that, with
\[
C_N=\#\{p>Q:p\text{ prime and completed by time }N\},
\]
one has
\[
\boxed{C_N=O(\sqrt{U_N}\,\ell_N).} \tag{10}
\]

In particular, this conclusion holds under \(\mu(7)<\infty\).

**Proof.** Enlarge \(Q\) so that every prime \(p>Q\) has total multiplicity 3 or 4. The lower bound follows from the three known emitters.

First suppose 11 is nonrecurring. Enlarge \(Q\) further so that every occurrence of \(pq\), for distinct primes \(p,q>Q\), lies after the last 11. This is possible by (2).

Let
\[
C_{c,N}=\#\{p>Q:\mu(p)=D_N(p)=c\},
\qquad c\in\{3,4\}.
\]

Consider two primes of total multiplicity \(c\). At the \(j\)-th occurrence \(t_j\) of \(pq\), its successor is
\[
2+j+D_{t_j}(p)+D_{t_j}(q). \tag{11}
\]
The product \(pq\) occurs at least three times, because each known emitter supplies it.

For \(c=3\), use \(j=3\). If both primes were complete at \(t_3\), the successor would be
\[
2+3+3+3=11,
\]
which is forbidden.

For \(c=4\), use \(j=1\). If both primes were complete at \(t_1\), the successor would again be 11.

In either case,
\[
D_{t_j}(p)+D_{t_j}(q)\le2c-1.
\]
The selected occurrence precedes joint completion of the primes. Their first product occurrence therefore also precedes joint completion, and its successor is at most
\[
3+(2c-1)=2c+2\le10. \tag{12}
\]

If the two primes are completed by \(N\), this successor occurs by \(N+1\). Distinct unordered pairs give distinct products and distinct successor positions. Hence
\[
\binom{C_{3,N}}2+\binom{C_{4,N}}2
\le
\sum_{x=3}^{10}D_{N+1}(x). \tag{13}
\]
By (7), the right-hand side is \(O(U_N\ell_N^2)\). Since \(C_N=C_{3,N}+C_{4,N}\), equation (10) follows.

Now suppose 11 recurs. It is a fourth emitter, so \(W_4\) is saturated by \(\{3,4,5,11\}\), all sufficiently large primes have total multiplicity four, and 13 is nonrecurring.

Use the third occurrence of \(pq\). If both primes were complete, its successor would be
\[
2+3+4+4=13.
\]
The same reasoning gives a first successor at most 10 and
\[
\binom{C_N}2\le\sum_{x=3}^{10}D_{N+1}(x).
\]
Again apply (7). ∎

### Consequence: most primes already reached by 3 must remain unfinished

The emitter 3 has supplied every sufficiently large prime \(p\le U_N\) by time \(N+1\). Yet Theorem 4 bounds the completed ones by
\[
O(\sqrt{U_N}\ell_N).
\]
Chebyshev gives
\[
\pi(U_N)\gg U_N/\ell_N.
\]
Therefore, under \(W_4\),
\[
\frac{\#\{Q<p\le U_N:p\text{ completed by }N+1\}}
{\pi(U_N)}
=
O\!\left(\frac{\ell_N^2}{\sqrt{U_N}}\right)\longrightarrow0. \tag{14}
\]

This is a proved necessary consequence of \(W_4\), not a contradiction: a proof must still exclude such persistent delays in completing prime visits.

## 5. The saturated case: a quantitative bound on the fourth emitter

### Theorem 5 — PROVED

Suppose \(W_4\) is saturated by
\[
\mathcal E=\{3,4,5,e\}.
\]
Then
\[
\boxed{D_N(e)=O(\sqrt{U_N}\,\ell_N^4).} \tag{15}
\]

**Proof.** Write
\[
V_N=D_N(4),\qquad Z_N=D_N(5),\qquad H_N=D_N(e),
\]
and
\[
L_N=\min(U_N,V_N,Z_N,H_N).
\]

Every sufficiently large prime through \(L_N\) has received its four emitter-supplied occurrences by \(N+1\). Under saturation it is complete. Theorem 4 therefore gives
\[
\pi(L_N)-O(1)\le C_{N+1}
=O(\sqrt{U_N}\ell_N). \tag{16}
\]

Two further inequalities follow directly from prime visits:
\[
V_N\ge\pi(\min(U_N,H_N))-O(1), \tag{17}
\]
because 3 and \(e\) supply two occurrences of each prime in that range; and
\[
Z_N\ge\pi(\min(U_N,V_N,H_N))-O(1), \tag{18}
\]
because 3, 4 and \(e\) supply three occurrences.

The successors of the second and third prime visits are respectively 4 and 5. The shifts to \(N+2\) cost only \(O(1)\).

By Corollary 2, each fixed emitter count is at most \(U_N\) times a fixed logarithmic power. Its logarithm is therefore \(O(\ell_N)\).

Set
\[
T_N=\min(U_N,H_N).
\]
Since both 3 and \(e\) recur, \(T_N\to\infty\). Applying Chebyshev to (17) and (18) gives
\[
V_N\gg T_N/\ell_N,\qquad
Z_N\gg T_N/\ell_N^2.
\]
Consequently,
\[
L_N\gg T_N/\ell_N^2,
\qquad
\pi(L_N)\gg T_N/\ell_N^3.
\]
Together with (16),
\[
T_N=O(\sqrt{U_N}\ell_N^4). \tag{19}
\]

The right-hand side is \(o(U_N)\). Thus \(H_N\ge U_N\) is impossible for sufficiently large \(N\); eventually \(T_N=H_N\). Equation (19) proves (15). ∎

### Exact remaining obstruction

To exclude any saturated case, it would suffice to prove, for its fourth emitter \(e\),
\[
D_N(e)\gg U_N^{1/2+\varepsilon} \tag{20}
\]
along an unbounded sequence of \(N\), for some fixed \(\varepsilon>0\).

This is weaker than comparability up to logarithmic powers. Neither (20) nor such comparability is proved here.

Equations (17)–(18) also show that a sufficiently strong lower bound for the fourth emitter would automatically produce lower bounds for 4 and 5. Thus separate comparability lemmas for all four emitters are unnecessary.

### Why the obvious local families do not force 11

The following are **local admissibility examples**, not alternative sequences satisfying the full recurrence.

At successive occurrences of \(2p\), take the prime counts
\[
(2,3,3,3,4).
\]
The successors are
\[
\boxed{6,8,9,10,12}. \tag{21}
\]
They avoid both 7 and 11. Four emitter-supplied occurrences can be assigned to visits \(1,2,3,5\), with the fourth prime occurrence preceding visit 5. The remaining product occurrence is an extra visit.

Likewise:

| Predecessor | Prime counts at successive visits | Successors |
|---|---|---|
| \(p^2\) | \(1,2,3,4\) | \(4,6,8,10\) |
| \(pq\) | \((1,1),(2,2),(2,3),(3,3),(4,4)\) | \(5,8,10,12,15\) |

For \(pq\), four emitter deliveries can occur at visits \(1,2,4,5\).

All displayed successors are divisible by 3, 4 or 5. Thus these histories avoid the values excluded merely by the emitter set \(\{3,4,5,11\}\), while never outputting 11.

They demonstrate a precise limitation: **successor formulas, monotonicity, and the mandatory four emitter deliveries alone do not force an output 11 from these individual families.** A successful argument needs additional global information.

## 6. The unsaturated case: what remains uncontrolled

Assume
\[
\mu(7)<\infty,\qquad \mathcal E=\{3,4,5\}.
\]
Every sufficiently large prime receives three emitter-supplied visits and at most one additional visit. In particular, 11 is nonrecurring.

Set
\[
L_N^{(3)}=\min(D_N(3),D_N(4),D_N(5)).
\]
Every sufficiently large prime through \(L_N^{(3)}\) has received its three emitter visits by \(N+1\).

For such a prime:

- if its total multiplicity is 3, it is already complete;
- if its total multiplicity is 4, its additional visit may still be arbitrarily far in the future.

Theorem 4 gives
\[
\#\{Q<p\le L_N^{(3)}:\mu(p)=3\}
=O(\sqrt{U_N}\ell_N), \tag{22}
\]
and
\[
\#\{p>Q:D_{N+1}(p)=4\}
=O(\sqrt{U_N}\ell_N). \tag{23}
\]

There is also partial control of nonemitter prime landings. If a nonemitter has already supplied a prime \(p\le L_N^{(3)}\), then by \(N+1\) the three emitter deliveries plus that extra delivery complete \(p\). Hence the number of such primes is bounded by (23).

What is not controlled is the timing of extra visits to the remaining primes.

The unjustified inference would be
\[
\text{“three emitter visits have occurred”}
\quad\Longrightarrow\quad
\text{“all visits have occurred.”} \tag{24}
\]
It is exactly this inference that saturation supplies and the unsaturated case lacks.

A sufficient missing lemma would give more than
\[
O(\sqrt{U_N}\ell_N)
\]
completed primes along arbitrarily large prefixes. The present results provide no such lower bound.

## 7. What transfers to an induction

### Theorem 6 — PROVED: a general completion criterion

Suppose:

1. \(W_r\) holds;
2. there are at least \(h\) emitters, with \(h\le r\);
3. for every \(c\in\{h,\ldots,r\}\), there is some \(j_c\in\{1,\ldots,h\}\) such that
   \[
   b_c=2+2c+j_c
   \]
   is nonrecurring.

Then, for a sufficiently large fixed \(Q\), the number \(C_N\) of completed primes greater than \(Q\) satisfies
\[
\boxed{C_N=O(\sqrt{U_N}\,\ell_N^{K/2})} \tag{25}
\]
for some fixed \(K\).

**Proof.** Every sufficiently large prime has total multiplicity in \(\{h,\ldots,r\}\). Partition the completed primes according to their total multiplicity \(c\).

For two primes in class \(c\), their product has at least \(h\) visits. Its \(j_c\)-th visit cannot follow joint completion, since it would output \(b_c\). Its first visit consequently precedes joint completion and has successor at most \(2c+2\le2r+2\).

Choosing \(Q\) beyond all relevant finite cutoffs, the injective pair count gives
\[
\sum_{c=h}^{r}\binom{C_{c,N}}2
\le
\sum_{x=3}^{2r+2}D_{N+1}(x).
\]
Corollary 2 bounds the right-hand side by \(O(U_N\ell_N^K)\). There are only finitely many classes, so (25) follows. ∎

This theorem does not require saturation. It isolates two requirements: suitable forbidden values and a contradictory lower bound on completed primes.

### Why recurrence through \(m\) does not supply the next step

For \(m\ge4\), recurrence of every value \(3,\ldots,m\) guarantees the emitters
\[
\{4\}\cup\{p\le m:p\text{ odd prime}\},
\]
a total of \(\pi(m)\) emitters.

If \(m+1\) is assumed nonrecurring, the prime budget is \(m-2\). Thus:

| Known recurrence through \(m\) | Target | Prime budget | Guaranteed emitters | Unfilled visits |
|---:|---:|---:|---:|---:|
| 4 | 5 | 2 | 2 | 0 |
| 5 | 6 | 3 | 3 | 0 |
| 6 | 7 | 4 | 3 | 1 |
| 7 | 8 | 5 | 4 | 1 |
| 8 | 9 | 6 | 4 | 2 |

The step to 7 is the first in this table where recurrence of the preceding interval does not itself saturate the budget.

Even comparability of the **known** emitter counts does not complete primes when the budget is unsaturated.

### The forbidden-value argument can fail independently later

The saturated criterion tests
\[
2r+3,\ldots,3r+2.
\]
Emitter arithmetic alone need not identify a nonrecurring value in this interval.

For example, the hypothetical six-emitter pattern
\[
\{3,4,5,7,17,19\}
\]
satisfies the immediate emitter-count and divisibility constraints. Every integer in
\[
15,16,17,18,19,20
\]
is divisible by one of these emitters.

This is not an asserted realization in A124056. It shows that the emitter budget and divisibility-minimality argument alone do not force a forbidden value in the required interval.

Thus three distinct difficulties remain for a general induction:

1. **Unsaturated budgets:** obtaining enough completed primes.
2. **Additional emitters:** proving sufficiently strong lower bounds for their counts.
3. **Forbidden values:** identifying an appropriate nonrecurring successor.

For 7, the forbidden-value difficulty is resolved above. The first two remain.

**No unconditional induction extending the known range beyond 6 is proved here.**

## 8. Unconditional structural and density statements

### Proposition 7 — PROVED

Every recurring value is divisible by an emitter:
\[
\boxed{\mathcal R\subseteq\bigcup_{e\in\mathcal E}e\mathbb N.} \tag{26}
\]

**Proof.** Among the recurring divisors of a recurring value \(x\), choose a divisibility-minimal one, \(e\). No proper divisor of \(e\) recurs, so \(e\) is an emitter. ∎

### Theorem 8 — PROVED

The following are equivalent:

1. Every integer \(m\ge3\) recurs.
2. Every odd prime recurs.
3. Infinitely many odd primes recur.
4. There are infinitely many emitters.
5. \(W_r\) fails for every positive integer \(r\).
6. The recurring set has upper natural density \(1\).

**Proof.** First, \(h\) distinct emitters supply at least \(h\) occurrences of every sufficiently large prime. For each \(1\le k\le h\), the \(k\)-th prime occurrence outputs \(k+2\). Hence
\[
h\text{ emitters}\quad\Longrightarrow\quad
3,4,\ldots,h+2\text{ recur}. \tag{27}
\]

The implications \(1\Rightarrow2\Rightarrow3\Rightarrow4\) are immediate, since every recurring odd prime is an emitter. Equation (27) gives \(4\Rightarrow1\), and also \(4\Rightarrow5\).

Conversely, failure of \(W_{m-3}\), for \(m\ge4\), means that infinitely many primes have at least \(m-2\) visits. Their \((m-2)\)-th visits output \(m\). Together with the established recurrence of 3, this proves \(5\Rightarrow1\).

Clearly \(1\Rightarrow6\).

Finally, if there are finitely many emitters, let
\[
q=\operatorname{lcm}\{e:e\in\mathcal E\}.
\]
By (26), no integer congruent to 1 modulo \(q\) is recurring. Therefore
\[
\overline d(\mathcal R)\le1-\frac1q<1.
\]
Thus \(6\Rightarrow4\). ∎

### Proposition 9 — PROVED

If 7 is nonrecurring, then
\[
\boxed{\overline d(\mathcal R)\le\frac7{11}.} \tag{28}
\]

**Proof.** The union of multiples of 3, 4 and 5 has density
\[
1-\left(1-\frac13\right)
 \left(1-\frac14\right)
 \left(1-\frac15\right)
=\frac35.
\]

If there is no fourth emitter, (26) gives the stronger bound \(3/5\).

Otherwise write the fourth emitter as \(e\). By (9), \(e\ge11\), it is coprime to 15, and \(4\nmid e\).

If \(e\) is odd, it is coprime to 60. The multiples of \(e\) outside the three existing sets have density \(2/(5e)\). Therefore
\[
\overline d(\mathcal R)
\le\frac35+\frac{2}{5e}
\le\frac35+\frac{2}{55}
=\frac7{11}.
\]

If \(e\) is even, its 2-adic valuation is one and \(e\ge14\). Among its multiples, the proportion avoiding divisibility by 3, 4 and 5 is
\[
\frac23\cdot\frac12\cdot\frac45=\frac4{15}.
\]
Thus
\[
\overline d(\mathcal R)
\le\frac35+\frac4{15e}
\le\frac35+\frac4{210}
=\frac{13}{21}<\frac7{11}.
\]
This proves (28). ∎

These density statements do not establish that infinitely many values recur. They describe the necessary structure if full recurrence, or recurrence of 7, fails.

## 9. Audit of the relevant earlier lines

| Location and quoted claim | Verdict | Explanation |
|---|---|---|
| ANS-011, lines 31–33: “\(F(n)\le n\)” | **CORRECT; justification supplied.** | It counts at most the \(n\) preceding indices. See (2). |
| ANS-012, lines 124–125: finite recurrence of 7 implies \(W_4\), and 6 is not an emitter | **CORRECT.** | Fifth prime visits output 7; 3 is a recurring proper divisor of 6. |
| ANS-012, lines 128–130: recurring 11 saturates \(W_4\), and 13 is nonrecurring | **CORRECT.** | A recurring 13 would be a fifth emitter. |
| ANS-012, lines 131–133: “The new difficulty is a lower bound for \(D(11)\)” | **CORRECT, with a quantitative refinement.** | Equations (17)–(18) propagate such a lower bound to 4 and 5. The sufficient target can be weakened to growth exceeding \(\sqrt U\log^4 U\). |
| ANS-012, lines 134–135: “11 does not recur. Then \(W_4\) is not saturated” | **GAP in the case split.** | Another fourth emitter may exist. The request repairs this by adding “and no other fourth emitter exists.” Proposition 3 handles the missing branch. |
| ANS-011, line 466: without saturation, nonemitters may supply large primes, “invalidating (26)” | **CORRECT for that exact inequality.** | The stronger proper-divisor-only bound is unavailable. But (4) adds \(D_{N+2}(3)\), recovering the needed fixed-value upper bounds without saturation. |
| ANS-012, lines 136–141: a fourth emitter or control of nonemitter prime outputs is needed | **GAP if interpreted as the only route.** | Theorem 4 applies directly without producing a fourth emitter. The remaining requirement is a lower bound on completed primes. |
| ANS-011, lines 472–480: the old \(2p\) lemma does not transfer when only 7 is forbidden | **CORRECT.** | The five-visit history (21) gives a stronger local example avoiding both 7 and 11. |

No local history or hypothetical emitter pattern above is claimed to be a counterexample to the initialized sequence.

## 10. Numerical verification

**NUMERICAL ONLY.** The independent program `check_parent_7.py` and its output `check_parent_7_results.json` were created (not included here).

The program:

- generated \(F(0),\ldots,F(200001)\) by summing divisor counts;
- independently generated \(F(0),\ldots,F(2000)\) directly from the defining count over preceding terms, with exact agreement;
- checked (4) for every \(0\le N\le5000\) and \(1\le x\le100\): **500,100 checks**;
- checked the monotonicity step in the pair argument on **258 local histories** for \((c,j)=(3,3),(4,1),(4,3)\);
- checked the displayed local successor histories and the arithmetic six-emitter pattern.

The final run exited successfully with all assertions passing.

Counts in the first \(T\) terms, meaning indices \(0,\ldots,T-1\), were:

| \(T\) | 3 | 4 | 5 | 6 | 7 | 11 | 13 |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 10,000 | 149 | 128 | 106 | 109 | 99 | 86 | 79 |
| 50,000 | 435 | 361 | 327 | 329 | 307 | 253 | 233 |
| 200,000 | 1,127 | 936 | 831 | 814 | 760 | 644 | 611 |

These computations do not establish recurrence, eventual multiplicities, or prime completion. No Lean verification was performed.

## 11. Search scope, independence, and unresolved claims

Our notes and status files were not read. The prior mathematical documents read were the ANS-011 and ANS-012 reports.

A limited literature search was conducted on **2026-12-05 JST**. Audit timestamps read using the prescribed date command were **22:08:08 JST** and **22:12:05 JST**. Searches covered:

- A124056 with “infinitely” and “infinitely often”;
- A124056 on arXiv;
- A124056 in `the-omega-institute/trureturing`;
- A124056 and question 376929 in Left to Solve repository and pull-request URLs.

The indexed [OEIS entry](https://oeis.org/A124056) supplies the definition and initial terms; direct opening of that page failed. The public [trureturing occurrence report](https://the-omega-institute.github.io/trureturing-mdbook/Problems/oeis-a124056-positive-integer-occurrence.html) describes an all-positive-integer **occurrence** theorem, which is weaker than recurrence of every value.

The searches did not identify a proof of recurrence of 7. This was not an exhaustive literature audit, and **no novelty claim is made**. No MathOverflow URL or Stack Exchange API was opened; MathOverflow results returned by the search engine were not followed or used.

**CONJECTURE, unresolved here:**
\[
\mu(7)=\infty.
\]

**CONJECTURE, unresolved here:**
\[
\mu(m)=\infty\qquad\text{for every }m\ge3.
\]

The precise remaining tasks are to exclude the slow fourth-emitter growth permitted by (15), or, in the genuinely unsaturated case, to prove that sufficiently many primes complete their visits sooner than the bound in Theorem 4 allows.