> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. **It has not been refereed.** Line references to the request
> and to earlier reports refer to their first versions. References to the request are replaced by short
> descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# The prime subsystem, relative visit rates, and the remaining clock obstruction

**Status: the requested power-law lower bound remains unproved. In particular, I do not prove (R3), even for \(k=4\), or recurrence of 7.**

The principal results established below are:

1. An unconditional comparison:
   \[
   \boxed{
   \frac{D_N(3)}{\log^2(D_N(3)+2)}
   \ll D_N(4)
   \ll D_N(3)\log(D_N(3)+2).
   }
   \]
2. A prime-crossing inequality that incorporates deliveries already guaranteed by a finite collection of emitters.
3. Under saturated \(W_4\), an improvement of the quoted fourth-emitter bound:
   \[
   \boxed{
   D_N(e)\ll \sqrt{D_N(3)}\log^3(D_N(3)+2).
   }
   \]
   If 7 is also nonrecurring, then
   \[
   \boxed{
   D_N(e)\ll \sqrt N\log(N+2).
   }
   \]
4. A precise limitation of the isolated prime subsystem: its identities, even supplemented by the odd prime-power and semiprime output formulas, permit arbitrarily slow clocks when the remaining composite transitions are unconstrained.

These are **proved relative-rate and conditional upper-bound results**, not an absolute power-law lower bound. Numerical evidence is reported separately.

Throughout, “full recurrence” means recurrence of every integer **at least 3**. Literally including 1 and 2, as in the request, would be false.

## 1. Definitions and inputs

Use zero-based indexing:
\[
F(0)=1,\qquad
F(n+1)=\#\{0\le j\le n:F(j)\mid F(n)\}.
\]
Set
\[
D_N(x)=\#\{0\le n\le N:F(n)=x\},\qquad
A_N(x)=\sum_{d\mid x}D_N(d),
\]
and
\[
U_N=D_N(3),\quad V_N=D_N(4),\quad Z_N=D_N(5),\quad
\ell_N=\log(U_N+2).
\]

The initialization and recurrence give
\[
\mu(1)=2,\qquad \mu(2)=1,\qquad F(n)\le n\quad(n\ge1).
\]
Indeed, the initial terms are \(1,1,2,3\), and thereafter the two ones and the current term force every successor to be at least 3.

Consequently:

- the \(j\)-th occurrence of an odd prime outputs \(j+2\);
- the \(j\)-th occurrence of 4 outputs \(j+3\);
- successive occurrences of any fixed value have strictly increasing successors.

The last assertion follows because its divisor counter increases by at least one between successive own occurrences. It implies consecutive-pair injectivity.

I use the established occurrence theorem and recurrence of \(3,4,5,6\) as inputs. An **emitter** is a recurring value with no recurring proper divisor. After its proper-divisor counts stabilize, an emitter \(a\) outputs
\[
D_n(a)+c_a,\qquad
c_a=\sum_{\substack{d\mid a\\d<a}}\mu(d),
\]
and therefore supplies every sufficiently large integer once.

In particular, \(3,4,5\) are emitters.

## 2. The exact finite prime subsystem

### Proposition 1 — PROVED: the missing terms in “closure”

For \(r\ge1\), define
\[
T_r(N)=\#\{p\text{ prime}:D_N(p)\ge r\}.
\]
Let
\[
B_N(m)=
\#\{0\le t<N:F(t)\text{ is composite},\ F(t+1)=m\}.
\]
Then, for every \(m\ge3\),
\[
\boxed{D_N(m)=T_{m-2}(N-1)+B_N(m).}
\tag{1}
\]

Here \(T_r(-1)=0\).

**Proof.** Every occurrence of \(m\ge3\) has a predecessor greater than 1. A prime predecessor produces \(m\) exactly at its \((m-2)\)-nd occurrence. This includes the unique occurrence of 2, which produces 3. Distinct prime predecessors give distinct successor positions. All remaining predecessors are composite and are counted by \(B_N(m)\). ∎

Thus the inequalities in the request are correct, with \(m\ge3\), and with an odd target prime when the target is denoted by \(p\). But the system is not closed as a clock equation: the quantities \(B_N(m)\) describe the composite transitions that it has discarded.

### Proposition 2 — PROVED: atomic births occur at the first missing integer

Suppose the first occurrence of a prime \(p\) is produced by an odd prime or by 4. Then, immediately before that occurrence, every positive integer smaller than \(p\) has already appeared.

**Proof.** If an odd prime \(q\) produces \(p\), it does so at its \((p-2)\)-nd occurrence. Its previous successors include
\[
3,4,\ldots,p-1.
\]
The initial segment supplies 1 and 2.

If 4 produces \(p\), its previous successors include \(4,\ldots,p-1\), while \(1,2,3\) appeared before the first 4. ∎

The same conclusion holds for sufficiently large prime births supplied by any fixed emitter: after stabilization, its outputs run consecutively through every sufficiently large integer, and the finitely many smaller integers have already appeared.

This answers part of “who visits a new prime first”: **an emitter can discover a large prime only when that prime is the first missing integer**. Composite nonemitters can discover primes beyond that frontier.

### Proposition 3 — PROVED: an explicit sparse-prime criterion

Call the odd primes and 4 the *atomic sources*. For a finite collection \(S\) of \(k\) distinct atomic sources, put
\[
b_N(q)=D_N(q)+2\quad(q\text{ odd prime}),\qquad
b_N(4)=D_N(4)+3,
\]
and
\[
L_N(S)=\min_{a\in S}b_N(a).
\]

Every prime \(p\ge5\) with \(p\le L_N(S)\) has at least \(k\) occurrences by time \(N+1\). Therefore
\[
\boxed{
Q_k(X)\ge
\left[
\pi\!\left(\min\{X,L_N(S)\}\right)
-\pi\!\left(\max\{3,\sqrt{N+1}\}\right)
\right]_+,
}
\tag{2}
\]
where
\[
Q_k(X)=\#\{3\le p\le X:p\text{ prime},\ t_k(p)\le p^2\}.
\]

**Proof.** Each source in \(S\) has emitted \(p\) by time \(N+1\). These are distinct occurrences because their predecessors differ. For \(p>\sqrt{N+1}\),
\[
t_k(p)\le N+1<p^2.
\]
Counting these primes proves (2). ∎

In particular, \(L_N(S)>2\sqrt{N+1}\) along an unbounded sequence of \(N\) would prove the corresponding instance of R3, by Bertrand’s postulate.

**Unresolved step:** no such lower bound is established for four sources. Mere recurrence of a source supplies no comparison between its counter and \(\sqrt N\).

## 3. An unconditional comparison between the counts of 4 and 3

### Theorem 4 — PROVED

As \(N\to\infty\),
\[
\boxed{
V_N\gg \frac{U_N}{\ell_N^2}.
}
\tag{3}
\]

Together with the elementary upper comparison,
\[
\boxed{
\frac{U_N}{\ell_N^2}\ll V_N\ll U_N\ell_N.
}
\tag{4}
\]

The lower bound uses two finite inequalities:
\[
\boxed{
V_{N+2}+Z_{N+2}
\ge
\pi\!\left(\left\lfloor\frac{U_N+2}{2}\right\rfloor\right)-1,
}
\tag{5}
\]
and
\[
\boxed{
V_{N+2}\ge \pi(\min\{U_N,Z_N\}+2)-1.
}
\tag{6}
\]

**Proof of (5).** For every odd prime
\[
p\le \frac{U_N+2}{2},
\]
the emitter 3 has supplied \(2p\) by time \(N+1\). Let \(s\) be the first occurrence of \(2p\). Its successor is
\[
F(s+1)=4+D_s(p).
\]

If \(D_s(p)=0\) or 1, this is respectively 4 or 5. If \(D_s(p)\ge2\), the second occurrence of \(p\) has already produced 4.

Thus each such \(p\) supplies an occurrence of 4 or 5 by \(N+2\), with predecessor in \(\{p,2p\}\). These predecessor sets are disjoint for distinct odd primes, so the assignment is injective. ∎

**Proof of (6).** Both 3 and 5 have supplied every odd prime
\[
p\le\min\{U_N,Z_N\}+2
\]
by \(N+1\). The second occurrence of each such prime produces a distinct 4 by \(N+2\). ∎

**Derivation of (3).** Two-step shifts change the relevant counts by \(O(1)\). Chebyshev’s lower bound applied to (5) gives
\[
V_N+Z_N\gg U_N/\ell_N.
\]
If \(V_N\) accounts for at least half this lower bound, (3) follows immediately. Otherwise
\[
Z_N\gg U_N/\ell_N,
\]
and (6) gives
\[
V_N\gg
\frac{\min(U_N,Z_N)}{\log(\min(U_N,Z_N)+2)}
\gg U_N/\ell_N^2.
\]

For the upper bound, 4 has emitted every prime from 5 through \(V_N+3\) by time \(N+1\). Their first occurrences produce distinct threes by \(N+2\), so
\[
\pi(V_N+3)\le U_N+O(1).
\]
Inverting Chebyshev’s bound yields \(V_N\ll U_N\ell_N\). ∎

This transfers the existing quasipolynomial lower bound for \(U_N\) to \(V_N\), with a smaller positive constant. It does **not** turn that bound into a fixed power of \(N\).

A concrete conditional consequence is:
\[
U_N\gg N^\theta,\quad\theta>\tfrac12
\quad\Longrightarrow\quad
t_2(p)\le p^2
\]
for every sufficiently large prime \(p\). Indeed, at \(N=p^2-1\), both \(U_N\) and \(V_N\) eventually exceed \(p\), and 3 and 4 supply two visits by \(p^2\).

The corresponding inference for four visits is missing.

**Exact failed continuation.** From \(V_N\) being large, one cannot write
\[
Z_N\ge\pi(V_N)-O(1).
\]
A third prime visit needs a third distinct source. Using only \(3,4,5\) gives
\[
Z_{N+2}\ge
\pi(\min\{U_N+2,V_N+3,Z_N+2\})-2,
\]
which already contains \(Z_N\) on the right.

## 4. Prime squares: a valid criterion, but no clock acceleration

### Proposition 5 — PROVED: the square criterion

Let \(s(p^2)\) be the first occurrence time of \(p^2\). For \(k\ge1\),
\[
\boxed{
\#\{p\text{ odd prime}:t_k(p)<s(p^2)\le N-1\}
\le D_N(k+3).
}
\tag{7}
\]

**Proof.** At \(s=s(p^2)\),
\[
F(s+1)=3+D_s(p).
\]
If \(D_s(p)=k\), this successor is \(k+3\). If \(D_s(p)\ge k+1\), the \((k+1)\)-st occurrence of \(p\), before \(s\), has already produced \(k+3\).

The assigned predecessor is either \(p\) or \(p^2\); these choices cannot coincide for different primes. ∎

Since \(s(p^2)\ge p^2\), and \(p\) and \(p^2\) cannot occupy the same position,
\[
t_k(p)\le p^2\quad\Longrightarrow\quad t_k(p)<s(p^2).
\]
Hence unbounded \(Q_k(X)\) implies recurrence of \(k+3\). This independently confirms ANS-016, lines 95–143.

### Proposition 6 — PROVED: the counter-world gives the reverse timing

Assume \(\mu(7)<\infty\). Then every sufficiently large prime \(p\) has total multiplicity \(c\in\{3,4\}\), and its last occurrence satisfies
\[
\boxed{T(p)>p^2.}
\tag{8}
\]

**Proof.** The fifth occurrence of an odd prime produces 7, so sufficiently large primes have at most four occurrences. The three emitters \(3,4,5\) supply at least three.

Choose \(p\) large enough that every occurrence of \(p^2\) is after the last 7. Put \(j=5-c\), which is 1 or 2. The \(j\)-th occurrence \(s_j\) of \(p^2\) exists, because the three emitters supply at least three occurrences.

If \(p\) were complete at \(s_j\), its successor would be
\[
2+j+c=7.
\]
Thus \(s_j<T(p)\), and \(p^2\le s_j<T(p)\). ∎

This is a necessary condition inside the counter-world, not a contradiction.

### Other prime powers and semiprimes

For an odd prime \(p\), at the \(j\)-th occurrence \(t\) of \(p^a\),
\[
\boxed{
F(t+1)=2+j+\sum_{i=1}^{a-1}D_t(p^i).
}
\tag{9}
\]
For distinct odd primes \(p,q\), at the \(j\)-th occurrence of \(pq\),
\[
\boxed{
F(t+1)=2+j+D_t(p)+D_t(q).
}
\tag{10}
\]
For \(2p\),
\[
\boxed{F(t+1)=3+j+D_t(p).}
\tag{11}
\]

These follow directly from the divisor sets.

**Exact failed acceleration step.** A first occurrence of \(p^a\), \(a\ge3\), does not have its output determined by \(D_t(p)\) alone: the intermediate prime-power counts in (9) are uncontrolled. Likewise, obtaining a prescribed output from \(pq\) requires control of both prime counts at the product’s actual occurrence time.

Even four labelled emitter deliveries admit the local square pattern
\[
p_1,\ (p^2)_1,\ p_2,\ (p^2)_2,\ p_3,\ (p^2)_3,\ p_4,\ (p^2)_4.
\]
Its square successors are
\[
4,6,8,10,
\]
and its prime successors are \(3,4,5,6\). It avoids 7, with each emitter’s prime delivery preceding its square delivery.

This is only a **local admissibility example**, not an alternative trajectory. It shows that these local constraints allow the last prime visit to wait until after the square’s first visit.

## 5. Prime crossings with already guaranteed deliveries

### Theorem 7 — PROVED

Let \(E=\{a_1,\ldots,a_h\}\) be distinct emitters. Choose a fixed \(Q\) beyond their exceptional initial output ranges. For sufficiently large \(N\), put
\[
L_N=\min_{a\in E}(D_N(a)+c_a).
\]
For every \(x\notin E\),
\[
\boxed{
\bigl[\pi(\min\{A_N(x),L_N\})-\pi(Q)\bigr]_+
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)
+D_{N+2}(h+3).
}
\tag{12}
\]

**Proof.** Every prime \(Q<p\le\min(A_N(x),L_N)\) is crossed at a unique unit increment of \(A(x)\).

A proper-divisor increment is charged to that proper-divisor occurrence.

An own increment at \(x\) produces an occurrence of \(p\) by \(N+1\). In addition, the \(h\) emitters have each supplied \(p\) by \(N+1\). These \(h+1\) occurrences are distinct because \(x\notin E\). The \((h+1)\)-st prime occurrence therefore produces \(h+3\) by \(N+2\).

Different primes give distinct charged occurrences of \(h+3\). ∎

For \(E=\{3,4\}\), an explicit version is
\[
\boxed{
\bigl[\pi(\min\{A_N(x),U_N+2,V_N+3\})-2\bigr]_+
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)+Z_{N+2},
\quad x\ne3,4.
}
\tag{13}
\]

This identifies exactly how a crossing by another source becomes an additional prime visit.

**Remaining limitation:** the left side stops at the delivery frontier \(L_N\). No estimate obtained here places that frontier beyond \(\sqrt N\) for four sources. Also, summing (12) over many \(x\) would reuse its \(D_{N+2}(h+3)\) budget; that repetition requires separate control.

## 6. Improved bounds for a fourth emitter under saturated \(W_4\)

### Theorem 8 — PROVED

Assume \(W_4\) is saturated by
\[
\mathcal E=\{3,4,5,e\}.
\]
Write \(H_N=D_N(e)\). Then
\[
\boxed{H_N\ll\sqrt{U_N}\,\ell_N^3.}
\tag{14}
\]

If additionally \(\mu(7)<\infty\), then
\[
\boxed{
H_N\ll
\min\{\sqrt{U_N}\,\ell_N^3,\ \sqrt N\log(N+2)\}.
}
\tag{15}
\]

These improve one logarithmic factor in each of the corresponding quoted bounds. They do not supply a contradictory lower bound.

**Proof.**

First, recall the unconditional crossing estimate, with its short proof:
\[
\pi(A_N(x))
\le
\sum_{\substack{d\mid x\\d<x}}D_N(d)+U_{N+2}.
\tag{16}
\]
Every crossed prime level belongs either to a proper-divisor event or to an own event that produces that prime. In the latter case, its first occurrence has produced a distinct 3 by \(N+2\).

Chebyshev inversion and induction over divisors give
\[
D_N(4),D_N(5),D_N(6),D_N(7),D_N(9)\ll U_N\ell_N,
\]
and then
\[
D_N(8),D_N(10)\ll U_N\ell_N^2.
\]
Consequently,
\[
\sum_{m=3}^{10}D_N(m)\ll U_N\ell_N^2.
\tag{17}
\]

Now let \(C_N\) count completed primes above a sufficiently large fixed cutoff. Saturation makes their total multiplicity exactly four.

Choose
\[
b=
\begin{cases}
11,&e\ne11,\\
13,&e=11.
\end{cases}
\]
The prime \(b\) is nonrecurring: otherwise it would be a fifth emitter. Enlarge the cutoff so every product \(pq\) under consideration occurs after the last \(b\).

For two completed primes \(p,q\), use the first occurrence of \(pq\) when \(b=11\), and the third when \(b=13\). This occurrence exists because the four emitters supply at least four product occurrences. If both primes were already complete at that occurrence, its successor would be \(b\), by (10). Therefore it occurs before joint completion, and at that time
\[
D_t(p)+D_t(q)\le7.
\]
The first occurrence of \(pq\) consequently has successor at most 10, by time \(N+1\). Distinct pairs give distinct product predecessors. Hence
\[
\binom{C_N}{2}\le\sum_{m=3}^{10}D_{N+1}(m),
\]
and (17) yields
\[
\boxed{C_N\ll\sqrt{U_N}\,\ell_N.}
\tag{18}
\]

Set
\[
L_N=\min(U_N,V_N,Z_N,H_N).
\]
Every sufficiently large prime through \(L_N\) has received all four deliveries by \(N+1\), and is complete. Thus
\[
\pi(L_N)-O(1)\le C_{N+1}.
\]
Because \(L_N\le U_N\), (18) implies
\[
L_N\ll\sqrt{U_N}\,\ell_N^2.
\tag{19}
\]

On the other hand, deliveries from \(3,4,e\) give
\[
Z_N\ge\pi(\min\{U_N,V_N,H_N\})-O(1).
\tag{20}
\]

By Theorem 4,
\[
M_N:=\min(U_N,V_N)\gg U_N/\ell_N^2.
\]
If \(H_N\ge M_N\), then (20) gives
\[
Z_N\gg U_N/\ell_N^3,
\]
and hence \(L_N\gg U_N/\ell_N^3\), contradicting (19) for large \(N\). Therefore eventually
\[
H_N<\min(U_N,V_N).
\]
Equation (20) now gives
\[
Z_N\gg H_N/\log(H_N+2),
\]
so
\[
L_N=\min(Z_N,H_N)\gg H_N/\log(H_N+2).
\]
Another application of Chebyshev gives
\[
\pi(L_N)\gg H_N/\log^2(H_N+2).
\]
Since \(H_N<U_N\), combining this with (18) proves (14).

Finally assume \(\mu(7)<\infty\). Proposition 6 says that no sufficiently large prime completed by \(N+1\) can exceed \(\sqrt{N+1}\). Since all primes through \(L_N\), apart from fixed exceptions, are complete, Bertrand’s postulate gives
\[
L_N\ll\sqrt N.
\]
Together with \(L_N\gg H_N/\log(H_N+2)\) and \(H_N\le N+1\), this proves the second bound in (15). ∎

The missing input remains a lower bound on \(H_N\). Neither recurrence of \(e\) nor the prime subsystem supplies one strong enough to contradict (14).

## 7. Why the isolated subsystem does not determine the clock

### Proposition 9 — PROVED for a relaxed system

There exists a sequence obtained by inserting terms into the actual sequence that preserves:

- occurrence of every positive integer;
- the exact successor rules at every prime and at 4;
- the exact rules at every odd prime power;
- the exact rules at every product of distinct odd primes;
- the exact rule at \(2p\) for every prime \(p\ge5\);
- the bound that the term at index \(n\) is at most \(n\);

but has only finitely many primes whose first occurrence is by \(p^2\). Its count of threes can also be made \(O(\sqrt{\log N})\).

**Construction and proof.** Let
\[
c_1<c_2<\cdots
\]
be the occurrence times of 6 in the actual sequence; these exist indefinitely by the established recurrence of 6.

After the original occurrence at \(c_i\), insert a finite block of additional sixes before continuing the original sequence through \(c_{i+1}\). Choose the block long enough that the new index \(S_i\) of the next original term satisfies
\[
S_i>
\max_{c_i<t\le c_{i+1}}F(t)^2,
\qquad
S_i\ge \exp((c_{i+1}+1)^2).
\tag{21}
\]

Every original prime occurrence after the first 6 now lies at an index exceeding the square of its value. Thus all but finitely many prime first visits miss the \(p^2\) deadline.

Inserted sixes neither change prime counts nor counts of 4. They also cannot divide an odd prime power, an odd semiprime, or \(2p\) with \(p\ge5\). Their insertion leaves the immediate successors of all these source values intact. The stated successor rules therefore remain exact.

Original terms only move to later indices, and inserted sixes occur after index 11, so the size bound is preserved.

Between \(S_i\) and \(S_{i+1}\), the count of threes is at most \(c_{i+1}+1\). Equation (21) bounds this by \(\sqrt{\log N}\). ∎

**Scope of the example.** This is not A124056. It violates the recurrence at 6, consecutive-pair injectivity, and the general own-event crossing rule for arbitrary composite counters. It is therefore **not** a countermodel to the full collection of available constraints.

It does prove the narrower point needed here: retaining the prime and listed accelerator identities does not control time. A successful argument must use additional information about the composite transitions that carry the delay.

### The low-\(\Omega\) bootstrap: the exact remaining step

The uniform estimate in ANS-016 validates the request:
\[
\Omega(F(t))\le K,\quad K=O(\log\log N)
\quad\Longrightarrow\quad
F(t+1)\le (U_N+3)N^{o(1)}.
\tag{22}
\]

Pair injectivity gives a precise consequence. Among the \(N\) pairs
\[
(F(t),F(t+1)),\qquad 0\le t<N,
\]
at most \(Y^2\) have both coordinates at most \(Y\). Therefore, for an integer \(Y\ge1\),
\[
\#\{1\le j\le N:F(j)>Y\}\ge\frac{N-Y^2}{2}.
\tag{23}
\]
If every low-\(\Omega\) predecessor has successor at most \(Y\), each term counted on the left comes from a high-\(\Omega\) predecessor. Hence
\[
\boxed{
\#\{0\le t<N:\Omega(F(t))>K\}
\ge\frac{N-Y^2}{2}.
}
\tag{24}
\]

Under a hypothetical \(U_N\le N^\theta\), \(\theta<1/2\), equation (22) makes \(Y^2=o(N)\). Thus this route forces at least \((1/2-o(1))N\) high-\(\Omega\) predecessor times.

**The failing line is the next one:** no proved upper bound here contradicts that temporal concentration. Sparsity of high-\(\Omega\) *integers* is not a bound on their total *visitation mass*.

The moment calculation in the request is also valid after matching horizons:
\[
\boxed{
\frac12\sum_x D_{N-1}(x)\bigl(D_{N-1}(x)+1\bigr)
\le
\sum_{t=0}^{N-1}F(t+1)
\le N\max_{0\le t\le N}F(t).
}
\tag{25}
\]
The \(j\)-th occurrence of any value has successor at least \(j\); summing proves the first inequality. This controls aggregate multiplicity but does not allocate any of it to primes or threes.

## 8. Numerical checks and measured slack

**Numerical only.** The independent program `prime_probe.py` generated
\[
F(0),\ldots,F(10003).
\]
A separate implementation using the literal history-counting definition agreed at every index \(0,\ldots,500\).

The final run exited successfully. Its assertions included:

| Check | Verified range or count |
|---|---:|
| Odd-prime successor formula | 2,283 occurrences |
| Successor formula at 4 | 128 occurrences |
| Odd prime-square formula | 270 occurrences |
| \(2p\) formula | 1,240 occurrences |
| Distinct odd-semiprime formula | 1,637 occurrences |
| Strict increase of repeated-value successors | 9,134 comparisons |
| Crossing bound with \(U_N+2\) as a two-step envelope | 640,064 cases: \(x\le64,\ N\le10000\) |
| Capped crossing inequality (13) | 620,062 cases: \(x\le64,\ x\ne3,4,\ N\le10000\) |
| Exact visit identities and finite delivery inequalities | 150,015 assertions |

No lifetime completion or counter-world assumption was numerically verified.

### Counts and prime contributions

Here “prime contribution” includes the unique prime-2 contribution to 3.

| Horizon | \(U_N\) | \(V_N\) | \(Z_N\) | \(D_N(7)\) |
|---:|---:|---:|---:|---:|
| 1,000 | 36 | 29 | 26 | 25 |
| 10,000 | 149 | 128 | 106 | 99 |

At \(N=10000\), identity (1) gives:

| Value \(m\) | \(D_N(m)\) | Prime contribution | Composite contribution |
|---:|---:|---:|---:|
| 3 | 149 | 149 | 0 |
| 4 | 128 | 120 | 8 |
| 5 | 106 | 100 | 6 |
| 6 | 109 | 89 | 20 |
| 7 | 99 | 82 | 17 |

Of the 148 odd-prime first visits observed by index 10000:

- one, the first 3, had predecessor 2;
- one, the first 5, had predecessor 4;
- the remaining 146 had composite predecessors.

Thus, in this prefix, all prime discoveries after 5 came from composite sources.

### Slack at \(N=10000\)

| Bound | Lower bound or certificate count | Actual corresponding count |
|---|---:|---:|
| \(2p\) injection (5) | 20 | \(V_{N+2}+Z_{N+2}=234\) |
| Sources 3 and 5, equation (6) | 27 | \(V_{N+2}=128\) |
| Three sources \(3,4,5\) | 26 | \(Z_{N+2}=106\) |
| Square certificates (7), \(k=4\) | 8 | \(D_N(7)=99\) |

For the ordinary crossing bound, the pairs
\[
\left(\pi(A_N(x)),\
\sum_{\substack{d\mid x\\d<x}}D_N(d)+U_N\right)
\]
were
\[
\begin{array}{c|rrrr}
x&3&4&6&64\\ \hline
\text{left side}&36&32&55&72\\
\text{right side}&151&152&301&488.
\end{array}
\]

Among these displayed finite comparisons, the square-certificate count loses the largest factor, about \(12.4\); the \(2p\) injection loses a factor \(11.7\). These finite ratios do not measure the principal asymptotic obstruction: the absence of a clock bound.

### R3 in a completely observed range

Because \(p^2\le10000\) for \(p\le100\), the following classifications are complete for the 24 odd primes in that range:

| \(k\) | Primes satisfying \(t_k(p)\le p^2\) | Exceptions |
|---:|---:|---|
| 1 | 24 | None |
| 2 | 24 | None |
| 3 | 23 | \(13\) |
| 4 | 22 | \(3,13\) |
| 8 | 19 | \(3,5,7,11,13\) |

For example,
\[
t_4(3)=13>9,\qquad
t_3(13)=171>169,\qquad
t_4(13)=184>169.
\]

Across all primes with an observed fourth visit by index 10000, 87 of 89 satisfied the deadline. This larger set is subject to an observation cutoff and is not a complete classification of all primes up to a value bound.

None of these computations proves infinitely many qualifying primes.

### Execution limitation

The project’s low-priority setting was rejected with
The planned large computation was abandoned. Only the small-prefix experiment reported above was completed. The initial instrumentation also contained a factor-classification error involving 1; that error was corrected before the successful final run.

The program and results (`prime_probe.py`, `prime_probe_results.json`) are not included here. No Lean process was run.

## 9. Verdicts, prior-work scope, and unresolved claims

| Requested step or attempted inference | Verdict |
|---|---|
| the request: prime-visit inequalities | **CORRECT**, with positive visit thresholds and odd target primes. Equation (1) supplies the exact composite remainder. |
| Treating those inequalities as a closed time-evolution system | **GAP.** Composite arrivals and their elapsed time remain uncontrolled. Proposition 9 isolates this limitation. |
| ANS-016 lines 95–143: prime-square criterion | **CORRECT.** Reproved in Proposition 5. |
| Recurrence or existence of \(t_k(p)\) implies a \(p^2\) deadline along infinitely many primes | **GAP.** No such quantitative implication was obtained. |
| Comparing 4 with 3 using \(2p\) and prime deliveries | **PROVED.** Equations (3)–(6). |
| Continuing that comparison to 5 using only the same sources | **GAP.** The third-visit inequality contains the unknown count \(Z_N\) itself. |
| Prime powers and semiprimes automatically accelerate prime visits | **GAP.** Their output identities are exact, but they do not bound the product occurrence times or synchronize divisor counts. |
| Saturated \(W_4\): fourth-emitter upper bound | **PROVED improvement.** Equations (14)–(15), still without a contradictory lower bound. |
| the request: low-\(\Omega\) successor bound | **CORRECT** using the uniform estimate. |
| the request: exclude concentration on high-\(\Omega\) terms | **GAP.** Equation (24) states precisely the concentration that must be ruled out. |
| the request: quadratic multiplicity bound | **CORRECT after horizon alignment**, as in (25); insufficient to force prime mass. |
| the request: every positive integer recurs | **WRONG literally.** The intended recurrence range must exclude 1 and 2. |

The bounded external prior-work check was completed by **2026-12-05 22:48:28 JST**, using a time read from the prescribed system command.

The searches included:

- OEIS A124056, confirming the recurrence and initial terms. [OEIS A124056](https://oeis.org/A124056)
- arXiv-indexed searches for `"A124056"` and `"factor-counting sequence"`; the final focused query `site:arxiv.org "A124056" "recurrence"` returned no results.
- GitHub issue search `repo:the-omega-institute/trureturing A124056`, which located the existing positive-integer-occurrence research unit. [Issue 31349](https://github.com/the-omega-institute/trureturing/issues/31349)
- GitHub pull-request search for `376929` in `lefttosolve2/open-math-agents`, inspecting the five returned results, including the independent occurrence proof. [PR 192549](https://github.com/lefttosolve2/open-math-agents/pull/192549)

These were bounded searches, not an exhaustive literature review; no priority claim is made. The parallel tasks and their answers, the requesting team's status files, MathOverflow, and the Stack Exchange API were not read.

**The outstanding mathematical requirement is still a lower bound tied to elapsed time.** The results above compare counters and sharpen conditional restrictions, but they establish neither a fixed-power lower bound for \(U_N\) nor unbounded \(Q_4(X)\). Consequently, they do not yet feed either requested criterion strongly enough to prove a new recurrence theorem.