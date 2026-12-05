> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. The request's blind condition was
> not fully met: the model read a status file of ours (it reports this itself below). Its §6, that W_2 is impossible
> for the parent sequence A124056 and hence 5 occurs infinitely often there, was checked by Claude
> (`ANS-009-claude-referee-of-ANS-007-008.md`) and is machine-checked in Lean (`five_infinite`,
> `lean/Landing/PFive.lean`). §2–§5 were found correct. References to the request are replaced
> by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# Rate bounds, the remaining obstruction, and the parent sequence

**Proved for A384336:** the proposed argument is repairable and gives
\[
\boxed{
W_2\Longrightarrow
C_N(3)\le \sqrt N+O\!\left(\frac{\sqrt N}{\log N}\right),
\qquad
C_N(4)=O(N^{1/4}).
}
\]

**Not proved:** a contradiction in \(W_2\) for A384336, or the same square-root bound under arbitrary \(W_r\).

**Proved for the parent sequence A124056:** \(W_2\) is impossible. Consequently, **5 occurs infinitely often**. A complete proof appears below. This does not establish the requested rate implication under an arbitrary failure of the parent conjecture.

**Blindness limitation:** I read a status file of the requesting team, following a general workspace instruction, before recovering the blind rule that prohibited it. That was a procedural error, so this report cannot be described as fully blind. I did not read the other prohibited folders or the other team's proof files.

## 1. Definitions and the referee verdict

For A384336, write
\[
C_N(x)=\#\{1\le t\le N:a(t)=x\},\qquad
\mu(x)=C_\infty(x),
\]
and
\[
U_N=C_N(3),\qquad V_N=C_N(4),\qquad
S=3\mathbb N\cup4\mathbb N.
\]

The hypothesis \(W_r\) means that all but finitely many odd primes have lifetime multiplicity at most \(r\).

The exact recurrence, for \(t\ge2\), is
\[
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1. \tag{1}
\]

After the initial occurrences of 1 and 2, their counts are 3 and 2. In particular,
\[
a(t)=3\Longrightarrow a(t+1)=U_t+2,
\]
and
\[
a(t)=4\Longrightarrow a(t+1)=V_t+4. \tag{2}
\]

I use the previously established consequences of \(W_2\):
\[
\mathcal E=\{3,4\},\qquad \mathcal R\subseteq S,
\]
every sufficiently large prime occurs exactly twice, both occurrences are supplied by these emitters, and
\[
V_N=O(\sqrt{U_N}). \tag{3}
\]
The last result is ANS-007, Theorem 8, beginning at line 348.

### Audit of the submitted sketch

| Location in the request | Verdict | Explanation |
|---|---|---|
| Request lines 13–16: a late successor 3 requires a first occurrence with no previously visited proper nontrivial divisor. | **CORRECT**, after fixing the initial cutoff. | This follows exactly from (1). Even predecessors are impossible; see §2. |
| Request lines 17–18: the predecessor is a first-visit prime or a fresh composite. | **CORRECT.** | These exhaust the possibilities. |
| Request lines 19–20: a sufficiently large prime first occurs after 3. | **CORRECT**, using ANS-007. | Equation (3) orders the two emitter occurrences. |
| Request lines 20–22: all primes through \(C_t(3)+2\) have appeared, hence a fresh composite exceeds its square. | **GAP in the unrestricted time statement; repairable.** | At a visit to 3, its newest output occurs at \(t+1\). At a fresh-composite time, the latest visit to 3 is strictly earlier, so the needed coverage holds by time \(t\). Finite exceptional primes must also be absorbed into a time cutoff. |
| Request lines 23–26: prime first visits contribute only \(o(C_N(3))\), giving the square-root bound at every large \(N\). | **CORRECT after supplying the last-event argument.** | Section 3 gives an explicit inequality and the stronger error term stated above. |
| Line 27: \(C_N(4)=O(N^{1/4})\). | **CORRECT.** | Combine the repaired estimate with (3). |
| Line 36: \(C_N(3)+2\approx\sqrt N\). | **GAP if interpreted as a two-sided estimate.** | Only an upper bound is proved. There is no established lower bound of order \(\sqrt N\). |

## 2. Exact characterization of a successor equal to 3

**Proposition 1 — CORRECT.** After a fixed initial cutoff, if \(x=a(t)\), then
\[
a(t+1)=3
\quad\Longleftrightarrow\quad
C_t(x)=1
\ \text{and}\
C_t(d)=0\quad(1<d<x,\ d\mid x). \tag{4}
\]

In particular, \(x\) is odd.

**Proof.** After the cutoff, \(x\ge3\), and (1) becomes
\[
a(t+1)=
2+C_t(x)+
\sum_{\substack{d\mid x\\1<d<x}}C_t(d).
\]
Here \(C_t(x)\ge1\), and every term in the sum is nonnegative. Equality to 3 is therefore equivalent to (4).

If \(x\) is even, the proper divisor 2 contributes 2. Thus an even \(x\ge4\) has successor at least 5 and cannot satisfy (4). ∎

Call a composite satisfying (4) a **fresh composite**.

**Proposition 2 — CORRECT, unconditional.** At every sufficiently late fresh-composite time \(t\),
\[
a(t)>(U_t+2)^2. \tag{5}
\]

**Proof.** The \(k\)-th visit to 3 outputs \(k+2\). At a fresh-composite time, \(a(t)\ne3\), so the latest visit to 3 occurred strictly before \(t\). Its output has therefore already appeared.

Consequently, every integer from the fixed initial threshold through \(U_t+2\) has appeared by time \(t\). Every smaller prime has also appeared once \(t\) exceeds a fixed cutoff.

Every prime factor of the fresh composite \(a(t)\) must consequently exceed \(U_t+2\). A composite has at least two prime factors counted with multiplicity, proving (5). ∎

The defining recurrence also gives
\[
a(t)\le t-2\qquad(t\ge3).
\]
Thus
\[
U_t+2<\sqrt{t-2} \tag{6}
\]
at every sufficiently late fresh-composite time.

Neither Proposition 1 nor Proposition 2 requires \(W_2\).

## 3. The square-root estimate, including times between fresh events

Let \(P_N\) count odd primes whose first occurrence has its successor within the prefix through \(N\). Let \(F_N\) count fresh-composite predecessors whose successor 3 is within that prefix, after the fixed cutoff.

Proposition 1 gives
\[
U_N=P_N+F_N+O(1). \tag{7}
\]

There is also the unconditional bound
\[
F_N\le\sqrt N+O(1). \tag{8}
\]

Indeed, if there is a fresh event in the prefix, let \(t\) be the last one. All \(F_N\) corresponding occurrences of 3 are present by time \(t+1\), so
\[
F_N\le U_{t+1}+O(1)=U_t+1+O(1)\le\sqrt N+O(1)
\]
by (6). If there is no such event, the assertion is immediate.

This explicitly handles arbitrary stretches between fresh-composite events.

### Specialization to \(W_2\)

First, (3) implies that every sufficiently large prime first occurs after 3. Otherwise, when 3 supplies a large prime \(q\), we would have
\[
U=q-2,\qquad V\ge q-4,
\]
contradicting \(V=O(\sqrt U)\).

Therefore
\[
P_N\le\pi(U_N+2)+O(1). \tag{9}
\]

Combining (7)–(9),
\[
\boxed{
U_N\le\sqrt N+\pi(U_N+2)+O(1).
} \tag{10}
\]

The elementary estimate \(\pi(x)=O(x/\log x)\) first gives \(U_N=O(\sqrt N)\). Substitution back into (10) then yields
\[
\boxed{
U_N\le\sqrt N+
O\!\left(\frac{\sqrt N}{\log N}\right).
} \tag{11}
\]

In particular,
\[
F_N=U_N-O(U_N/\log U_N).
\]
Thus, under \(W_2\), asymptotically almost every occurrence of 3 follows a fresh composite.

Finally, (3) and (11) give
\[
\boxed{V_N=O(N^{1/4}).} \tag{12}
\]

These are conditional upper bounds. No matching lower bounds are asserted.

## 4. What extends to general \(W_r\)

The unconditional identity and estimate
\[
U_N=P_N+F_N+O(1),\qquad F_N\le\sqrt N+O(1) \tag{13}
\]
remain valid.

The issue is controlling \(P_N\).

Under \(W_r\), let the finite emitter set be \(\mathcal E\), with
\[
h=|\mathcal E|,\qquad 2\le h\le r.
\]
For each emitter \(e\), its sufficiently late outputs are
\[
C_t(e)+b_e
\]
for a fixed integer \(b_e\). Put
\[
M_N=\max_{e\in\mathcal E}\bigl(C_N(e)+b_e\bigr).
\]

Let \(H_N\) count sufficiently large primes whose first occurrence, completed by the relevant prefix, was supplied by a nonemitter. Then
\[
P_N\le\pi(M_N)+H_N+O(1),
\]
and hence
\[
\boxed{
U_N\le\sqrt N+\pi(M_N)+H_N+O(1).
} \tag{14}
\]

This is a general, explicit version of the argument.

### Saturation and its limitation

Each sufficiently large prime has \(h\) distinct occurrences supplied by the emitters. Under \(W_r\), at most \(r-h\) additional occurrences remain available.

Consequently, if \(h=r\), then
\[
H_N=0.
\]
But even then, (14) does not yield the desired bound unless the emitter frontier \(M_N\) is controlled relative to \(U_N\).

For example, the additional hypotheses
\[
M_N=O(U_N),\qquad H_N=o(U_N) \tag{15}
\]
give
\[
U_N\le(1+o(1))\sqrt N.
\]
If \(H_N=O(U_N/\log U_N)\), they give the stronger error term in (11).

For \(W_2\), both requirements follow from the two-emitter description and (3). For arbitrary \(W_r\), they have not been proved here.

**Exact failed extension:** replacing
\[
P_N\le\pi(U_N+2)+O(1)
\]
by the same assertion under arbitrary \(W_r\) is unjustified. Additional emitters may have larger counters, and when \(h<r\), nonemitters retain prime-occurrence capacity.

Thus I do **not** establish the nontrivial statement
\[
\text{failure of the full conjecture}
\Longrightarrow C_N(3)=O(\sqrt N).
\]

## 5. Where the remaining terms can go under \(W_2\)

The following results sharpen the counting picture without producing a contradiction.

### 5.1 Uniform bounds for sources with bounded \(\Omega\)

Let \(\Omega(x)\) count prime factors with multiplicity.

**Proposition 3 — CORRECT.** Under \(W_2\), for every fixed \(k\ge1\),
\[
\boxed{
\max_{\substack{x\ge2\\\Omega(x)\le k}}C_N(x)
=
O_k\!\left((U_N+1)(\log(U_N+2))^{k-1}\right).
} \tag{16}
\]

**Proof.** Choose \(Q\) so that every prime above \(Q\) occurs exactly twice, supplied by 3 and 4. Every source \(x\notin\{3,4\}\) therefore omits every prime above \(Q\) from its output stream.

For such a source, put
\[
B_N(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d).
\]
At its last visit through \(N\), its successor is at least \(C_N(x)\). The Slot Lemma gives
\[
\pi(C_N(x))\le B_N(x)+O(1), \tag{17}
\]
with a constant independent of \(x,N\). Inverting an elementary Chebyshev lower bound gives
\[
C_N(x)=O\!\left((B_N(x)+1)\log(B_N(x)+2)\right). \tag{18}
\]

For \(k=1\), the prime 3 has count \(U_N\); every other prime has a uniformly bounded lifetime multiplicity. This proves the base case.

If \(\Omega(x)\le k\), every proper nontrivial divisor has at most \(k-1\) prime factors, and
\[
\tau(x)\le2^k.
\]
Induction bounds \(B_N(x)\) by
\[
O_k\!\left((U_N+1)(\log(U_N+2))^{k-2}\right).
\]
Equation (18) adds one logarithmic factor. The exempt sources 3 and 4 satisfy the asserted bound directly. ∎

For example,
\[
C_N(6),C_N(9)=O(U_N\log U_N),
\]
and the same argument for 8 gives
\[
C_N(8)=O(V_N\log V_N).
\]

In particular, every fixed finite set of values occupies \(o(N)\) positions under \(W_2\).

### 5.2 Fresh composites must be produced by sources of growing complexity

**Proposition 4 — CORRECT.** Under \(W_2\), along fresh-composite events \(a(t)\),
\[
\boxed{\Omega(a(t-1))\longrightarrow\infty.} \tag{19}
\]

**Proof.** Fix \(k\). Suppose \(y=a(t-1)\) has \(\Omega(y)\le k\). By (1) and (16),
\[
a(t)
\le
O_k\!\left(U_t(\log U_t)^{k-1}\right).
\]
Here the counts of 3 at \(t-1\) and \(t\) agree because \(a(t)\) is composite.

But freshness requires
\[
a(t)>(U_t+2)^2.
\]
For sufficiently large \(U_t\), these bounds contradict one another. Thus only finitely many fresh events can have \(\Omega(a(t-1))\le k\). Since \(k\) was arbitrary, (19) follows. ∎

Combining this with §3 gives a necessary feature of \(W_2\):

> Almost every occurrence of 3 must come through a transition  
> \[
> y\longrightarrow x\longrightarrow3,
> \]
> where \(x\) is fresh, \(x>U^2\), and the number of prime factors of \(y\) eventually exceeds every fixed bound.

This identifies a specific place where an additional estimate could contradict \(W_2\). It does not itself supply that estimate.

### 5.3 Bounded-\(\Omega\) values outside \(S\) carry only \(o(N)\) positions

**Proposition 5 — CORRECT.** Under \(W_2\), for each fixed \(k\), there is a constant \(A_k\) such that
\[
x\notin S,\quad\Omega(x)\le k
\Longrightarrow \mu(x)\le A_k. \tag{20}
\]

**Proof.** For primes outside \(S\), uniform boundedness follows from \(W_2\) and finiteness of the exceptional set.

Every divisor of an integer outside \(S\) is also outside \(S\). Inductively, the proper-divisor lifetime sum is uniformly bounded for \(\Omega(x)\le k\). Apply (18) and let \(N\) increase. ∎

Integers with at most \(k\) prime factors have natural density zero. For completeness, take a finite set of primes \(F\) and \(0<z<1\). If \(\Omega(n)\le k\), then
\[
1\le z^{-k}z^{\omega_F(n)},
\]
where \(\omega_F(n)\) counts prime divisors from \(F\). Averaging this periodic function gives
\[
\limsup_{X\to\infty}\frac{\#\{n\le X:\Omega(n)\le k\}}X
\le z^{-k}\prod_{p\in F}\left(1-\frac{1-z}{p}\right).
\]
The product tends to zero as \(F\) increases, by divergence of the sum of reciprocal primes.

Since \(a(t)\le N\) within the relevant prefix, (20) therefore implies
\[
\boxed{
\#\{t\le N:a(t)\notin S,\ \Omega(a(t))\le k\}=o(N).
} \tag{21}
\]

Thus, for every fixed \(k\), all but \(o(N)\) positions must contain either:

- a multiple of 3 or 4; or
- a value with more than \(k\) prime factors.

Neither alternative has been excluded.

### 5.4 Successors and the proposed \(\sqrt N\) split

The existing multiplicity classifications remain useful:

| Source, for sufficiently large primes | Lifetime multiplicity | Successor information |
|---|---:|---|
| Prime \(p\) | \(2\) | \(3,4\) |
| \(2p\) | \(2\) or \(3\) | \(6,8\), optionally \(9\) |
| \(p^2\) | \(2,4,\) or \(5\) | \(4,6\); or \(3,4,6,8\), optionally \(9\) |
| \(pq\), \(p\ne q\) | \(2,3,\) or \(6\) | The finite patterns of ANS-007, Lemma 3 |
| \(3p\) | Not uniformly bounded in lifetime by those classifications | \(2+U_t+C_t(p)+C_t(3p)\) |
| \(4p\) | Likewise | \(4+V_t+C_t(p)+C_t(2p)+C_t(4p)\) |

At sufficiently late times, both emitter frontiers are at most \(U_t+2\). Therefore a term larger than \(U_t+2\):

- is composite;
- was not supplied by either emitter.

This does not force its successor into a fixed finite set. Sources such as \(3p\) and \(4p\) have growing divisor contributions.

The split at \(\sqrt N\) therefore does not close the argument. Even below \(\sqrt N\), a growing collection of multiples of 3 or 4 can carry substantial multiplicity. For instance, applying (16) separately to the possible values \(3p\le\sqrt N\) gives an aggregate bound as large as
\[
O\!\left(\frac{\sqrt N}{\log N}\,U_N\log U_N\right)=O(N),
\]
which supplies no contradiction.

**Exact missing inequality:** an aggregate \(o(N)\) occupancy bound for the remaining multiples of 3 or 4 and the high-\(\Omega\) sources. Pointwise bounds and fixed-\(k\) capacity estimates do not provide it.

## 6. The parent sequence A124056: \(W_2\) is impossible

Let
\[
F(0)=1,\qquad
F(n+1)=\#\{j\le n:F(j)\mid F(n)\},
\]
and write
\[
D_N(x)=\#\{0\le n\le N:F(n)=x\}.
\]

The sequence starts
\[
1,1,2,3,\ldots
\]
and thereafter stays at least 3. Thus
\[
D_\infty(1)=2,\qquad D_\infty(2)=1.
\]

Its exact divisor identity is
\[
F(n+1)=\sum_{d\mid F(n)}D_n(d). \tag{22}
\]

For odd primes and odd semiprimes, the formulas coincide with those for A384336. The important even-source formulas differ:
\[
\begin{aligned}
F(n)=4&\Longrightarrow F(n+1)=3+D_n(4),\\
F(n)=6&\Longrightarrow F(n+1)=3+D_n(3)+D_n(6),\\
F(n)=2p&\Longrightarrow F(n+1)=3+D_n(p)+D_n(2p).
\end{aligned} \tag{23}
\]

### 6.1 Both 3 and 4 recur

Universality supplies infinitely many distinct primes. The first occurrence of every odd prime outputs 3, so 3 recurs and is an emitter.

If infinitely many primes occur twice, their second occurrences output 4, so 4 recurs.

Otherwise \(W_1\) holds. Every sufficiently large prime then occurs exactly once, supplied by 3. Fix one such prime \(p\). For all but finitely many other such primes \(q\), the first occurrence of \(pq\) follows the last occurrence of \(p\), and its successor is
\[
3+1+D_n(q)\in\{4,5\}.
\]
Hence 4 or 5 recurs. Either would be an additional emitter, forcing every sufficiently large prime to occur twice, contradicting \(W_1\).

Thus 4 recurs as well.

The emitter assertion used here follows directly from (22): when all proper-divisor counts stabilize, successive visits to a recurring source have consecutive successors.

### 6.2 Consequences of assuming \(W_2\)

Assume \(W_2\) for the parent. The two emitters 3 and 4 exhaust the prime-occurrence budget. Hence:

- every sufficiently large prime occurs exactly twice, once from each emitter;
- every recurring value is divisible by 3 or 4;
- 5 and 7 occur only finitely often.

Write
\[
U=D_N(3),\qquad V=D_N(4),\qquad W=D_N(6).
\]

### 6.3 The first occurrence of \(2p\) must precede that of \(p\)

Choose \(p\) sufficiently large that all relevant occurrences lie after the last occurrences of 5 and 7.

At the \(j\)-th occurrence of \(2p\), put \(c_j=D_n(p)\). Its successor is
\[
3+j+c_j,\qquad 0\le c_j\le2. \tag{24}
\]

There are at least two occurrences of \(2p\), supplied by the two emitters.

If \(c_1=1\), the first occurrence outputs 5, impossible.

If \(c_1=2\), then \(c_2=2\), and the second occurrence outputs 7, also impossible.

Therefore
\[
c_1=0.
\]
The first occurrence of \(2p\) precedes the first occurrence of \(p\), and outputs 4.

Every sufficiently large prime \(p\le U\) has already appeared through the emitter 3 by time \(N\). The preceding occurrences of 4 just constructed are distinct. Consequently,
\[
\boxed{V\ge\pi(U)-O(1).} \tag{25}
\]

### 6.4 A semiprime count contradicts (25)

First,
\[
\pi(V)\le U+O(1). \tag{26}
\]
Indeed, the emitter 4 has supplied all sufficiently large primes through \(V\), and their first occurrences have produced distinct occurrences of 3 within the prefix.

Also,
\[
\pi(W)\le U+O(1). \tag{27}
\]

To see this directly, at successive visits to 6 the outputs are
\[
3+j+U_j,
\]
where \(U_j\) is the count of 3 at that visit. Up to the last such output, at most \(U\) integers in \([5,\text{output}]\) can be missing: initial omissions and later gaps are charged to the initial value and subsequent increments of \(U_j\).

Every sufficiently large prime is missing from this stream, since its two occurrences are already supplied by 3 and 4. The last output is at least \(W\), proving (27).

Elementary prime estimates now give
\[
V+W=O(U\log U). \tag{28}
\]

Put
\[
L=\min(U,V),
\qquad
R(L)=\#\{p:Q<p\le L,\ p\text{ prime}\},
\]
with \(Q\) beyond all fixed exceptions.

Every prime counted by \(R(L)\) has completed both occurrences by time \(N\). For two distinct such primes \(p,q\), the first occurrence of \(pq\) must precede their joint completion. Otherwise it would output
\[
3+2+2=7,
\]
which is forbidden.

At its first occurrence, the successor lies in \(\{3,4,5,6,7\}\). Excluding 5 and 7 leaves \(\{3,4,6\}\). Distinct products yield distinct successor positions, all within the prefix. Therefore
\[
\binom{R(L)}2\le U+V+W=O(U\log U). \tag{29}
\]

But (25) gives
\[
L\gg\frac{U}{\log U},
\]
and hence
\[
R(L)\gg\frac{U}{(\log U)^2}.
\]
Substitution into (29) yields
\[
\frac{U^2}{(\log U)^4}=O(U\log U),
\]
or
\[
U=O((\log U)^5).
\]
This contradicts \(U\to\infty\).

Therefore
\[
\boxed{W_2\text{ is impossible for A124056}.} \tag{30}
\]

Infinitely many odd primes consequently occur at least three times, and their third occurrences output 5:
\[
\boxed{5\text{ occurs infinitely often in A124056}.} \tag{31}
\]

This is a mathematical proof, not a numerical inference or a claim of literature novelty.

### 6.5 What this says about the requested parent rate bound

The fresh-composite argument also applies to the parent: after stabilization, a successor 3 requires a first occurrence with no visited proper nontrivial divisor. Thus its analogue of
\[
D_N(3)=P_N+O(\sqrt N)
\]
holds unconditionally.

However, the general failure implication
\[
\text{parent conjecture fails}\Longrightarrow D_N(3)=O(\sqrt N)
\]
is **not proved here**. The theorem above excludes \(W_2\); it does not exclude \(W_r\) for all larger \(r\), nor control their prime-first-visit term.

The supplied lower bound \(N^{c/\log\log N}\) would be compatible with an \(O(\sqrt N)\) upper bound, so those two rate estimates alone would not contradict one another.

## 7. Numerical verification and limitations

**Numerical only.** The program `check_rate.py` (not included here) was executed successfully.

| Check | A384336 | A124056 |
|---|---:|---:|
| Terms generated | 20,001 | 20,001 |
| Initial terms compared with an independent direct count over eligible indices | 1,500 | 1,500 |
| Late transitions checked for the exact successor-3 characterization | 19,994 | 19,994 |
| Slot inequalities checked | 19,995 | 19,997 |
| Fresh-composite successors observed in those late transitions | 0 | 0 |

The zero fresh-composite count matters: these computations do **not** provide nonvacuous experimental tests of the large fresh-composite events required by hypothetical \(W_2\).

An exhaustive enumeration of nondecreasing prime-count arrays in \(\{0,1,2\}\), for lengths 2 through 8, also recovered:

- the three prime-square patterns from ANS-007;
- the parent \(2p\) patterns
  \[
  (0,1,2),\qquad(0,1,2,2),
  \]
  with successors
  \[
  (4,6,8),\qquad(4,6,8,9).
  \]

These are finite checks of local constraints, not simulations of \(W_2\).

No Lean verification was performed. An additional Python byte-compilation check was blocked when Python attempted to create a system-cache directory outside the permitted workspace. That compilation attempt was not retried or worked around; the earlier direct execution and its assertions had already succeeded.

No external prior-work search was performed, and no novelty claim is made.

## 8. Unresolved claims and exact stopping points

| Claim | Status |
|---|---|
| \(W_2\Rightarrow C_N(3)\le\sqrt N+O(\sqrt N/\log N)\) for A384336 | **PROVED.** |
| \(W_2\Rightarrow C_N(4)=O(N^{1/4})\) for A384336 | **PROVED**, using ANS-007. |
| Under \(W_2\), fresh composites producing 3 must themselves be produced by sources with \(\Omega\to\infty\) | **PROVED.** |
| \(W_2\) is impossible for A384336 | **UNRESOLVED.** No aggregate bound excludes the remaining high-complexity sources and growing multiples of 3 or 4. |
| Arbitrary failure of the A384336 conjecture implies \(C_N(3)=O(\sqrt N)\) | **UNRESOLVED.** Equation (14) leaves uncontrolled emitter frontiers and nonemitter prime first visits. |
| \(W_2\) is impossible for A124056; hence 5 recurs | **PROVED.** |
| Arbitrary failure of the parent conjecture implies \(D_N(3)=O(\sqrt N)\) | **UNRESOLVED.** Excluding \(W_2\) does not settle larger \(W_r\). |