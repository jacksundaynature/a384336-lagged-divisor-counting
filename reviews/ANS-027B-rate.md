> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Claude checked only Proposition 1, Proposition 3 (both constructions rebuilt and verified numerically) and, lightly, the structure of Theorem 4 (`ANS-030-claude-referee-of-ANS-027A.md` §8). **Everything else in this report has not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-027B — Exact-source pseudo-trajectories: two constructions, a common lower bound, and finite optimization**

**Status.** The definition as written admits an explicit level-\(E_0\) family with
\[
(\theta,h,\mu)=(0,1,1).
\]
It exploits a missing condition: the counts of \(1,2\) are not explicitly frozen.

With the intended normalization \(C_t(1)=3,\ C_t(2)=2\), I construct a level-\(E_0\) family with
\[
(\theta,h,\mu)=\left(\frac12,\frac12,\frac12\right),
\]
and prove
\[
\theta\ge \frac1{2\rho}=0.2892435129157808\ldots,\qquad \zeta(\rho)=2,
\]
for every requested exactness level. This lower bound uses only the normalized relaxation conditions; additional exact-source equalities are unnecessary.

I do **not** obtain a normalized construction with \(\theta<1/2\), a stronger lower exponent at a higher level, or a proof that \(5\) occurs infinitely often. Finite searches supply certified minima and several complete extinction trees, but no reliable asymptotic empirical exponent.

Here **PROVED** denotes an argument supplied below; **NUMERICAL** denotes an executed finite computation.

---

**1. Definitions and necessary qualifications**

Write
\[
C_t(x)=\#\{j\le t:b(j)=x\},\qquad
F_t(x)=\sum_{d\mid x}C_t(d),
\]
and
\[
U=C_N(3),\quad V=C_N(4),\quad
H=\sum_x\frac{C_N(x)}x,\quad
M=\max_{j\le N+1}b(j).
\]
The recurrence starts at source position \(t=2\); \(b(1)=1,b(2)=2\) are prescribed. This agrees with the eligible-history definition of [A384336](https://oeis.org/A384336).

I distinguish two models.

- **Literal model:** precisely the conditions in the request.
- **Normalized model:** additionally
  \[
  \boxed{C_t(1)=3,\qquad C_t(2)=2\quad(t\ge5).} \tag{NF}
  \]

Condition (NF) is required for the assertion in line 22 that an exact \(3\)-source outputs \(C_t(3)+2\). Without it, the exact formula is
\[
b(t+1)=C_t(1)+C_t(3)-1.
\]

For asymptotic assertions the exceptional cutoff is fixed independently of \(N\). Otherwise choosing the cutoff at the terminal horizon would make the tail restrictions vacuous.

To avoid the duplicated notation \(E_3\), write
\[
E_{3\mathbb N}=\{x:3\mid x\},\qquad
E_K^\Omega=\{x:\Omega(x)\le K\}.
\]
The request’s \(E_2\) equals \(E_3^\Omega\). Its \(E_1\) consists of \(E_0\), all semiprimes, and the additional numbers \(4p\). The listed \(p^2,2p,3p\) are already semiprimes.

The searches retain \(E_0\) when adding the other exact-source sets. Under (NF) and the true first seven terms, this makes no difference: the \(E_0\) equalities are automatic, as proved in Section 3.

The listed pseudo-trajectory conditions do **not** automatically retain every theorem about genuine \(W_2\) trajectories. In particular, neither
\[
V\sim\sqrt U
\quad\text{nor}\quad
M\ge U^{2-o(1)}
\]
is imposed by the definition. The normalized construction below violates both. If those are intended as additional axioms, that construction does not address the resulting stronger model.

---

**2. A literal level-\(E_0\) construction with optimal exponent \(0\)**

**Proposition 1 — PROVED.** Under the literal definition, there are arbitrarily long level-\(E_0\) pseudo-trajectories with a fixed true initial segment, a fixed cutoff, and \(U_N=3\).

Begin with
\[
P=(1,2,1,1,2,4,5,3,3,4,6,\;1,3,6,7,4).
\]
Its first eleven terms are the true sequence. For any \(q\ge8\), append
\[
(8,4),(9,4),\ldots,(q,4). \tag{1}
\]
Take cutoff \(T=16\).

At the end of \(P\),
\[
C(1)=4,\quad C(2)=2,\quad C(3)=3,\quad C(4)=3,
\]
and every integer through \(7\) has appeared.

The nonstandard transitions in the seed are valid:

- At source position \(11\), \(6\to1\) satisfies \(1\le F_{11}(6)-1=7\).
- The new \(1\) outputs \(3\), since its count is now \(4\).
- At position \(13\), the exact transition is
  \[
  3\to6,\qquad F_{13}(3)-1=4+3-1=6.
  \]
- The second \(6\) outputs \(7\), strictly above its previous output \(1\), and below its counter bound \(10\).
- The first \(7\) outputs \(4\), exactly.

In the appended tail, the visit to \(4\) immediately before \(m\) has rank \(m-5\), so
\[
F_t(4)-1=4+2+(m-5)-1=m.
\]
Every \(m\ge8\) is fresh. If \(m\) is prime, its exact successor is
\[
4+1-1=4.
\]
If \(m\) is composite, the upper envelope also permits \(m\to4\).

Consequently:

- every required \(E_0\) equality holds;
- all outputs at each source strictly increase;
- ordered pairs are distinct;
- the temporal bound holds;
- no \(5\) occurs after \(T\);
- every tail prime occurs once, immediately after \(4\);
- coverage holds because \(4\) emits consecutive integers.

The terminal quantities are
\[
N=2q+1,\qquad U=3,\qquad V=q-5,\qquad M=q,
\]
and
\[
H=\frac q4+\log q+O(1).
\]
Thus
\[
\boxed{(\theta,h,\mu)=(0,1,1).} \tag{2}
\]
Since \(U\ge1\), no negative exponent is possible. Hence \(0\) is optimal for the literal \(E_0\) problem. ∎

**NUMERICAL verification.**

| \(q\) | \(N\) | \(U\) | \(V\) | \(H\) | \(M\) |
|---:|---:|---:|---:|---:|---:|
| 16 | 33 | 3 | 11 | 10.214062 | 16 |
| 64 | 129 | 3 | 59 | 23.577224 | 64 |
| 256 | 513 | 3 | 251 | 72.957678 | 256 |
| 1,024 | 2,049 | 3 | 1,019 | 266.342509 | 1,024 |
| 4,096 | 8,193 | 3 | 4,091 | 1,035.728437 | 4,096 |

This construction is a counterexample to the literal normalization inference, not to any theorem about the true sequence.

---

**3. A normalized level-\(E_0\) construction**

First, an elementary rigidity observation identifies what \(E_0\) adds.

**Lemma 2 — PROVED.** With (NF), the true first seven terms, increasing source outputs, and the upper envelope, all \(E_0\) equalities already hold.

For an odd prime \(p\), the \(j\)-th source visit has upper bound \(j+2\). Its first output is at least \(3\), and strict increase makes its \(j\)-th output at least \(j+2\). Equality follows.

For \(4\), the true first output is \(5\). Its \(j\)-th output is therefore at least \(j+4\), exactly its upper bound. The prime \(2\) has no further visits under (NF). ∎

Thus the meaningful strengthening beyond normalized \(E_0\) starts at composite sources.

**Proposition 3 — PROVED.** There are normalized level-\(E_0\) pseudo-trajectories with fixed cutoff and
\[
(\theta,h,\mu)=\left(\frac12,\frac12,\frac12\right).
\]

Choose \(q\ge23\), \(q\equiv11\pmod{12}\), and put
\[
B=\{12,24,\ldots,q-11\},\qquad n=|B|=\frac{q-11}{12}.
\]

Start with
\[
P_0=(1,2,1,1,2,4,5,3,3,4,6,\;3,5,4). \tag{3}
\]
Again, the first eleven terms are true. For \(m=7,\ldots,q\), append
\[
(m,3,m-1,4). \tag{4}
\]
Then append
\[
(q+1,\max B). \tag{5}
\]
Starting at this last \(\max B\), traverse the complete directed graph on \(B\), including loops, always choosing the smallest unused outgoing target. Stop when no outgoing edge remains.

Take cutoff \(T=14\).

**Verification of the seed and marching blocks.**

The seed’s relaxed transition \(6\to3\) has upper bound \(7\). Its subsequent \(3\to5\) and \(5\to4\) transitions are exact.

Before block \(m\), the current source is \(4\), with
\[
C(3)=C(4)=m-4.
\]
Thus \(4\) outputs \(m\). The fresh \(m\) outputs \(3\), after which \(3\) outputs
\[
(m-3)+2=m-1.
\]
The source \(m-1\), on its second visit, outputs \(4\).

Every ordinary source in this phase has outputs \(3,4\). These satisfy the upper envelope; for primes they are exact. Every prime at least \(7\) is delivered only by \(4\) and \(3\), at most twice. Coverage follows from the consecutive \(4\)-outputs.

At the end of the blocks,
\[
C(3)=C(4)=q-3.
\]
The next exact output of \(4\) is \(q+1\).

**Verification of the bulk.**

The fresh source \(q+1\) is divisible by \(12\), so its counter bound is at least \(2q-1\). It can therefore output \(\max B\).

Every \(x\in B\) has already appeared twice, with outputs \(3,4\). Throughout the bulk,
\[
F_t(x)-1
\ge C_t(1)+C_t(2)+C_t(3)+C_t(4)+C_t(x)-1
\ge2q.
\]
All bulk targets are at most \(q-11\). Hence the time-dependent upper envelope holds throughout.

The greedy traversal uses all \(n^2\) edges. Indeed, a maximal trail in this balanced graph can stop only at its starting vertex. If it stops there, every incoming edge to that vertex has been used. But the edge to \(\max B\) is the last outgoing edge in every vertex’s ordered list. Therefore every outgoing list has been exhausted.

Bulk outputs strictly increase at each source and exceed its earlier outputs \(3,4\). All bulk sources and targets are composite, and none is an emitter. Thus exactness at \(E_0\), prime restrictions, and emitter coverage remain satisfied. Temporal bounds hold because these targets are at most \(q+1\), while the bulk begins after \(4q-O(1)\) positions.

**Counts and exponents.**

The exact formulas are
\[
\boxed{N=4q-9+n^2,\qquad U=V=q-3,\qquad M=q+1.} \tag{6}
\]
Also,
\[
H=
4+\frac7{12}(q-3)
+2\sum_{j=5}^{q-1}\frac1j
+\frac1q+\frac1{q+1}
+\frac n{12}\sum_{j=1}^n\frac1j. \tag{7}
\]
Therefore
\[
N\asymp q^2,\qquad H\asymp q\log q,
\]
which proves the claimed exponents. ∎

**NUMERICAL verification.**

| \(q\) | \(N\) | \(U=V\) | \(H\) | \(M\) |
|---:|---:|---:|---:|---:|
| 23 | 84 | 20 | 19.050105 | 24 |
| 47 | 188 | 44 | 34.833818 | 48 |
| 95 | 420 | 92 | 65.285083 | 96 |
| 191 | 980 | 188 | 125.311968 | 192 |
| 383 | 2,484 | 380 | 244.956821 | 384 |
| 767 | 7,028 | 764 | 484.764103 | 768 |
| 1,535 | 22,260 | 1,532 | 966.745778 | 1,536 |
| 3,071 | 77,300 | 3,068 | 1,936.773597 | 3,072 |

This repairs the emitter equalities missing from ANS-023A’s construction. It does not repair exactness at composite sources.

---

**4. A common lower bound for every normalized level**

**Theorem 4 — PROVED.** Fix the exceptional cutoff \(T\). Every normalized pseudo-trajectory satisfying the enumerated tail rules obeys
\[
\boxed{
H\ge N^{1/2-o(1)},\qquad
H\le (U+1)^{\rho+o(1)}N^{o(1)},\qquad
U\ge N^{1/(2\rho)-o(1)}.
} \tag{8}
\]
More precisely, for each fixed \(s>\rho\),
\[
H\le (U+1)^sN^{o(1)}.
\]
These statements hold independently of the additional exact-source set.

The proof below explains why recurrence equalities can be replaced by distinct outputs under the counter envelope.

Put
\[
P_N(x)=\sum_{\substack{d\mid x\\3\le d<x}}C_N(d),\qquad
L_N(x)=b_x+C_N(x)+P_N(x),
\quad b_x=2+2\mathbf1_{2\mid x}.
\]
Bounded endpoint errors are absorbed into constants below.

**Step 1: prime exclusion still bounds nonemitter counts.**

A nonemitter \(x\ge5\) has \(C_N(x)\) distinct outputs in \([1,L_N(x)]\). At most \(T+O(1)\) of them are primes at least \(5\). Hence
\[
C_N(x)\le L_N(x)-\pi(L_N(x))+T+O(1),
\]
so
\[
\pi(L_N(x))\le P_N(x)+O_T(1).
\]
Prime-count inversion gives
\[
\boxed{
C_N(x),\,L_N(x)
\ll_T (P_N(x)+1)\log(P_N(x)+2).
} \tag{9}
\]
The standard prime estimates needed here follow, for example, from [DLMF §27.12](https://dlmf.nist.gov/27.12).

This argument counts available distinct output values. It does not require outputs to equal their counters.

**Step 2: control \(V\) by \(U\).**

Coverage from the \(4\)-stream guarantees visits to the primes below \(V+O(1)\). Every first visit to an odd prime outputs \(3\), by Lemma 2. Thus
\[
\pi(V+O(1))\le U+O(1),
\]
and consequently
\[
V\ll(U+1)\log(U+2). \tag{10}
\]

Combining (9) and (10), for \(R=O_T(\log(N+2))\),
\[
C_N(x)\le R(U+1)+R\sum_{\substack{d\mid x\\d<x}}C_N(d).
\]
Choose \(s_0=O(\log\log(N+3))\) with
\[
R(\zeta(s_0)-1)\le\tfrac12.
\]
Summing against \(x^{-s_0}\) yields the coarse occupancy estimate
\[
\boxed{
A_N(X):=\sum_{x\le X}C_N(x)
\le (U+1)\exp\!\bigl(O_T((1+\log X)\log\log(N+3))\bigr).
} \tag{11}
\]

**Step 3: bounded complexity outside \(S\) gives a small successor.**

The complement of \(S=3\mathbb N\cup4\mathbb N\) is divisor-closed and contains neither emitter.

Inducting on \(k=\Omega(x)\) in (9), using \(\tau(x)\le2^k\), gives
\[
x\notin S,\quad \Omega(x)\le k
\quad\Longrightarrow\quad
C_N(x),L_N(x)\le R_k:=\exp(O_T((k+1)^2)). \tag{12}
\]
Indeed, if the preceding complexity levels are bounded by \(B_{k-1}\), then
\(P_N(x)\le2^kB_{k-1}\). Equation (9) increases \(\log B_k\) by
\(O_T(k+\log(k+2))\), whose sum is \(O_T(k^2)\).

Each occurrence of such an \(x\), apart from the final endpoint, has a successor at most \(R_k\). Equation (11) therefore gives
\[
G_k(N):=\#\{t\le N:b(t)\notin S,\ \Omega(b(t))\le k\}
\le (U+1)\exp(O_T((k+1)^2\log\log(N+3))). \tag{13}
\]

**Step 4: choose a uniformly dense bounded-complexity set.**

There is \(K=O(\log\log N)\) such that, uniformly for \(1\le X\le N+1\),
\[
\#\{m\le X:\Omega(m)>K\}\le\varepsilon X,
\qquad
\varepsilon=\frac1{4\mathfrak h_{N+1}}. \tag{14}
\]

For completeness, take \(r=3/2\). The multiplicative function
\(g=r^\Omega*\mu\) is nonnegative, with
\(g(p^a)=(r-1)r^{a-1}\). Therefore
\[
\sum_{m\le X}r^{\Omega(m)}
\le X\prod_{p\le X}\left(1+\frac{r-1}{p-r}\right)
\ll X(\log(2X))^3.
\]
One elementary bound for the product uses
\(\sum_{p\le X}p^{-1}\le e\log\zeta(1+1/\log X)\).
Markov’s inequality, with a sufficiently large constant in
\(K=O(\log\log N)\), proves (14).

Since \(S^c\) has density \(1/2\),
\[
\Phi=\{x\notin S:\Omega(x)\le K\}
\]
satisfies, for any fixed \(\delta<1/2\) and sufficiently large \(N\),
\[
|\Phi\cap[1,X]|\ge\delta X-O(1),
\qquad
G_K(N+1)\le(U+1)N^{o(1)}. \tag{15}
\]

**Step 5: recover the constant-coefficient divisor envelope.**

For a source \(x\), let \(r_x\) count its outputs in \(\Phi\). Distinctness of source outputs gives
\[
C_N(x)\le(1-\delta)L_N(x)+r_x+O(1).
\]
Since \(r_x\le G_K(N+1)\),
\[
C_N(x)\le\kappa P_N(x)+B,\qquad
\kappa=\frac{1-\delta}{\delta},\quad
B\le(U+1)N^{o(1)}. \tag{16}
\]

Fix \(s>\rho\), and choose \(\delta<1/2\) sufficiently close to \(1/2\) that
\[
\kappa(\zeta(s)-1)<1.
\]
Weighted summation of (16) gives
\[
\boxed{D_s:=\sum_x C_N(x)x^{-s}\le(U+1)N^{o(1)}.} \tag{17}
\]

The pointwise recursion in (16) also implies that every source with
\(\Omega(x)\le K\) has successor at most
\[
Q\le B\exp(O_s(K^2))\le(U+1)N^{o(1)}. \tag{18}
\]
For example, the majorant \(w(1)=1,\ w(x)=1+\kappa\sum_{d\mid x,d<x}w(d)\)
satisfies \(\max_{\Omega(x)\le k}w(x)\le\exp(O_s(k^2))\).

**Step 6: transfer harmonic mass.**

Let \(r(x)\) count source visits to \(x\) whose outputs have \(\Omega\le K\), omitting the last source if necessary, and put
\[
W=\sum_x\frac{r(x)}x,\qquad R_*=\sum_xr(x).
\]
By (14), distinct source outputs imply
\[
(1-\varepsilon)C_N(x)
\le\varepsilon(P_N(x)+b_x)+r(x)+\text{endpoint error}.
\]
Using
\[
\sum_{x\le M}\frac{P_N(x)}x
\le(\mathfrak h_M-1)(H-4),
\]
weighted summation gives
\[
H\ll W+1. \tag{19}
\]

Every counted low-complexity output has its next successor at most \(Q\).
These successor positions are distinct, so
\[
R_*\le A_{N+1}(Q)\le Q^sD_s+O(1).
\]
Hölder’s inequality now gives
\[
W\le D_s^{1/s}R_*^{\,1-1/s}
\ll D_sQ^{s-1}+O(1)
\le(U+1)^sN^{o(1)}. \tag{20}
\]

**Step 7: the harmonic lower bound also survives relaxation.**

Set
\[
G=\sum_{x\le M}\frac{F_N(x)}x\le\mathfrak h_MH.
\]
For
\[
A(u)=\#\left\{2\le t\le N-2:\frac{b(t+2)}{b(t)}\ge u\right\},
\]
pair distinctness and the upper envelopes give
\[
A(u)\le\frac{HG}{u}.
\]
Indeed, for a fixed first value \(x\), possible middle values satisfy
\(y<F_N(x)\) and \(F_N(y)>ux\); the divisor-sum bound counts at most
\(F_N(x)H/(ux)\) such values.

The logarithms telescope:
\[
\sum_{t=2}^{N-2}
\left(1+\log\frac{b(t+2)}{b(t)}\right)\ge N-3.
\]
Integrating the positive parts gives
\[
N-3\le eHG\le e\mathfrak h_MH^2. \tag{21}
\]
Thus \(H\ge N^{1/2-o(1)}\). Combining this with (20), then letting
\(s\downarrow\rho\), proves (8). ∎

The numerical evaluation performed here was
\[
\rho=1.7286472389981836181351030102976915\ldots.
\]

---

**5. Results for the requested hierarchy**

The following table concerns the **normalized** model.

| Exact-source level | Asymptotic construction obtained | Lower exponent proved |
|---|---|---:|
| \(E_0\) | Proposition 3: \((\theta,h,\mu)=(1/2,1/2,1/2)\) | \(1/(2\rho)\) |
| \(E_1\) | None | \(1/(2\rho)\) |
| \(E_2=E_3^\Omega\) | None | \(1/(2\rho)\) |
| \(E_K^\Omega\), every fixed \(K\ge3\) | None | \(1/(2\rho)\) |
| \(E_{\bar S}\) | None | \(1/(2\rho)\) |
| \(E_{3\mathbb N}\) | None | \(1/(2\rho)\) |
| Full exactness | None with an infinite admissible tail | \(1/(2\rho)\) |

For the literal model, Proposition 1 proves that the optimal \(E_0\) exponent is \(0\). I do not establish a positive lower exponent for the other literal levels without (NF). The normalized theorem must not be silently applied to them.

The first strengthening at which the explicit normalized construction fails is \(E_1\). This is a failure of the construction, not a nonexistence theorem for that level.

---

**6. Finite searches for minimum \(U_N\)**

**Search specification.**

For each run:

1. The entire true prefix through position \(T\) was fixed.
2. Conditions were imposed on newly appended positions after \(T\).
3. Counts of \(1,2\) were frozen.
4. Increasing outputs and counter bounds used the complete prefix history.
5. Prime multiplicity counted occurrences after the cutoff; earlier occurrences were exceptional-prefix data.
6. Coverage was checked explicitly.

This prefix requirement is stronger than merely sharing a fixed true initial segment. In particular, extinction from the true prefix through \(T=25\) does not contradict Proposition 3, whose word first diverges at position \(12\).

Two searches were implemented:

- exhaustive depth-first enumeration, recording all horizon minima when the tree completed;
- budgeted decision search for \(U_N\le u\), certifying a minimum only when a witness existed and every lower budget had been excluded.

A node-limit termination was recorded as **UNKNOWN**, never as infeasibility.

**Certified minima — NUMERICAL.**

For \(T=25\):

| \(N\) | \(E_0\) minimum | \(E_{3\mathbb N}\) minimum |
|---:|---:|---:|
| 30 | 3 | 3 |
| 40 | 3 | 3 |
| 50 | 3 | 4 |
| 60 | 3 | 4 |
| 80 | between 3 and 4 | 5 |
| 100 | between 3 and 4 | 5 |

The two intervals are not certified exact minima.

For \(T=79\), the fixed prefix contains eight \(3\)'s:

| Level | Horizons with certified minimum \(8\) |
|---|---|
| \(E_0\) | \(80,90,100,120,150,200\) |
| \(E_1\) | \(80,90,100,120\) |
| \(E_3^\Omega\) | \(80,90,100,120\) |
| \(E_{\bar S}\) | \(80,90,100,120,150,200\) |
| \(E_{3\mathbb N}\) | \(80,90,100\) |

For \(T=197\), the fixed prefix contains eleven \(3\)'s:

| Level | Certified minimum |
|---|---|
| \(E_0\) | \(11\) at \(N=200,225,250,300,400,600\) |
| \(E_1\) | \(11\) at \(N=200,225,250,300\) |
| \(E_3^\Omega\) | \(11\) at every \(197\le N\le216\) |
| \(E_4^\Omega\) | \(11\) at every \(197\le N\le212\) |
| \(E_5^\Omega\) | \(11\) at every \(197\le N\le212\) |

At \(T=197,N=1000\), an \(E_0\) witness with \(U_N=12\) was found. Whether \(11\) is feasible remained **UNKNOWN** at the imposed node limit.

**Complete extinction trees — NUMERICAL.**

Here “maximum \(N\)” means that a valid word of length \(N+1\) exists, but no longer word exists from that fixed prefix.

| \(T\) | Level | Maximum \(N\) | Entire tree states |
|---:|---|---:|---:|
| 7 | \(E_0\) | 17 | 21 |
| 7 | \(E_1\) | 10 | 5 |
| 25 | \(E_1\) | 29 | 6 |
| 25 | \(E_{\bar S}\) | 29 | 6 |
| 79 | \(E_K^\Omega,\ K\ge4\) | 78 | 1 |
| 197 | \(E_3^\Omega\) | 216 | 427 |
| 197 | \(E_4^\Omega\) | 212 | 100 |
| 197 | \(E_5^\Omega\) | 212 | 100 |
| 197 | \(E_6^\Omega\) | 200 | 5 |

At \(T=25\), exactness forces the continuation
\[
6,10,9,8,10,10,
\]
after which the last \(10\) must output \(11\). That prime output from a nonemitter is forbidden.

At \(T=79\), the current source is \(16\), with exact output \(17\). Hence any level making \(16\) exact dies immediately.

**Empirical exponents.**

The certified plateaus have finite-window log-log slope \(0\). They do not establish exponent \(0\) asymptotically.

For \(E_{3\mathbb N}\), \(T=25\), the certified minima give
\[
\frac{\log(5/3)}{\log(100/40)}=0.5574929506502401\ldots,
\]
whereas the narrower window gives
\[
\frac{\log(5/4)}{\log(100/50)}=0.32192809488736235\ldots.
\]
This instability, together with prefix-dependent extinction, prevents a defensible asymptotic exponent estimate.

**Correction to the fully exact benchmark.**

The request's claim that full exactness dies at the next 5 is correct for “full exactness plus no \(5\)” alone. With all the listed tail restrictions, the first failure can precede the next \(5\).

| \(T\) | Next true \(5\): position | Maximum \(N\), no-\(5\) alone | Maximum \(N\), all listed rules |
|---:|---:|---:|---:|
| 7 | 14 | 12 | 10 |
| 25 | 73 | 71 | 29 |
| 79 | 97 | 95 | 78 |
| 197 | 270 | 268 | 200 |

For example, after \(T=7\), the true transition \(6\to7\) already violates the nonemitter prime prohibition.

---

**7. The exact equalities that block the constructions**

The failures are explicit and independently checked.

| Family | Strengthening | First failing transition | Required exact output |
|---|---|---|---|
| Literal, Proposition 1 | \(E_1\), \(E_K^\Omega\) for \(K\ge2\), \(E_{3\mathbb N}\) | \(t=11:\ 6\to1\) | \(7\) |
| Normalized, Proposition 3 | Same levels | \(t=11:\ 6\to3\) | \(7\) |
| Literal | \(E_{\bar S}\) | \(t=21:\ 10\to4\) | \(7\) |
| Normalized | \(E_{\bar S}\) | \(t=27:\ 10\to3\) | \(7\) |

For the normalized construction, the first obstruction is
\[
\boxed{F_{11}(6)-1=4+C_{11}(3)+C_{11}(6)=7\ne3.} \tag{22}
\]

More generally, at an exact source \(x\ge3\),
\[
b(t+1)=3
\iff
x\text{ is odd},\quad C_t(x)=1,\quad P_t(x)=0. \tag{23}
\]
The marching phase deliberately uses fresh composites with already visited proper divisors as predecessors of \(3\). Increasing outputs and upper bounds permit this; exactness forbids it.

This identifies a limitation of the hierarchy. At level \(E_K^\Omega\), relaxed sources with \(\Omega>K\) can still output \(3\) despite having visited proper divisors. One cannot import the genuine recurrence’s classification of predecessors of \(3\) to prove that all such predecessors already lie in \(E_K^\Omega\); that would assume the missing equality.

**An exact slack identity — PROVED.**

At a normalized source visit define
\[
\Delta_t=L_t(b(t))-b(t+1)\ge0.
\]
For consecutive visits \(u<v\) to the same source \(y\),
\[
\boxed{
b(v+1)-b(u+1)
=
1+\#\{s:u<s<v,\ 3\le b(s)<y,\ b(s)\mid y\}
+\Delta_u-\Delta_v.
} \tag{24}
\]
This follows by subtracting the two counter expressions. At an exact source, both slack terms vanish, recovering ANS-025B’s window identity.

Equation (24) isolates what relaxed vertices can do: an increase in slack can absorb proper-divisor increments without producing the corresponding increase in actual outputs.

**A bound using the forced connector after \(3\) — PROVED.**

Let
\[
I=\{t:2\le t\le N-1,\ b(t)=3\}.
\]
For \(t\in I\), put
\[
k_t=C_t(3)+2=b(t+1),\qquad z_t=b(t+2).
\]
The \(k_t\)'s are distinct and at most \(U+2\). Therefore
\[
\begin{aligned}
\sum_{t\in I}(z_t+1)
&\le\sum_{t\in I}F_{t+1}(k_t)\\
&\le\sum_{k\le U+2}F_N(k)\\
&=\sum_d C_N(d)\left\lfloor\frac{U+2}{d}\right\rfloor\\
&\le (U+2)H.
\end{aligned}
\]
Thus
\[
\boxed{\sum_{t\in I}(b(t+2)+1)\le(U+2)H.} \tag{25}
\]

For the subset \(I_E=\{t\in I:k_t\in E\}\), exactness gives the temporal identity
\[
\boxed{
\sum_{t\in I_E}(z_t+1)
=
\sum_{s\le N}
\#\{t\in I_E:s\le t+1,\ b(s)\mid k_t\}.
} \tag{26}
\]
A divisor visit of value \(d\) can contribute to at most
\[
\left\lfloor\frac{U+2}{d}\right\rfloor
\]
of these forced connector counters.

This replaces the general \(M/d\) sharing capacity by \(O(U/d)\) for this particular family of counters. It still does not yield a stronger exponent: there is no proved lower bound making the demand on the left large enough. The construction’s long bulk occurs after its last visit to \(3\), so these connector inequalities do not directly charge that bulk.

---

**8. Referee findings and verification record**

| Location | Verdict | Finding |
|---|---|---|
| The request: literal definition implies output \(C(3)+2\) | **GAP; repairable** | Add (NF). Proposition 1 disproves the inference without it. |
| The request: hierarchy notation | **GAP in specification** | \(E_3\) has two meanings; \(E_1\) also contains some \(\Omega=3\) values. Explicit sets were used throughout. |
| The request: full exactness dies at the next \(5\) | **WRONG with all listed rules** | A nonemitter prime output can occur first; the table above gives examples. |
| The request: a genuine uniform lower exponent \(>1/2\) would contradict \(W_2\) | **CORRECT** | No such exponent is proved here. |
| ANS-023A, lines 248–250: initial word used in its relaxation | **CORRECT for its stated weaker relaxation** | Its \(t=6\) transition is \(4\to3\), whereas exactness requires \(5\). Proposition 3 repairs this emitter failure. |
| ANS-025A, lines 779–787: connector (48) | **CORRECT failure diagnosis** | It violates even the upper envelope. Neither construction here uses that connector. |

The computational artifacts (not included here) are `constructions.py`, `search.py`, `optimize.py`, `audit.py` and their result files.

**Executed verification:**

- Both constructions checked at all 13 displayed sizes.
- Every required equality, upper envelope, temporal bound, increasing-output condition, pair condition, cutoff condition, prime budget, and coverage condition checked.
- Direct eligible-history counting also checked construction words of length below \(2{,}000\).
- **1,584 saved search witnesses**, containing **222,064 source transitions**, independently verified.
- **14 small search cases** compared with an independent breadth-first enumeration using direct-history validation.
- Exact normalized count and harmonic formulas checked at all eight sizes.
- Inequality (25) checked on the normalized constructions and every saved normalized witness.

On **2026-12-06 JST**, I searched for A384336 and targeted indexed results from arXiv, `the-omega-institute/trureturing`, and Left to Solve pull requests. These searches returned no matching proof resolving the requested hierarchy. This was a limited search, not an exhaustive priority audit. Direct OEIS retrieval failed, although its indexed entry was available. No novelty claim is made.
