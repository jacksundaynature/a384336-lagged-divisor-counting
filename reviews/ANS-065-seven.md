> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). **Not refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

PROVED: For each prime \(p\ge7\), at most \(P_{p+1}\) first-\(4\) semiprime births can use \(p\) while \(C(p)=1\) and \(V>U\), where \(P_k\) is the \(k\)-th prime.

## Executive summary

- **Recurrence of \(7\) remains unresolved.** This answer does not eliminate a persistently fast \(4\)- or \(5\)-clock.
- **PROVED, unconditionally:** The bound in the first line is \(O(p\log p)\). During every counted birth, \(U\le p-3\). This is a genuine window bound, but is too large to exclude the required traffic.
- **PROVED about the labelled local-history relaxation:** For every \(K\), \(K\) first-\(4\) births can share one prime. All products can have histories \((4,8,9,12)\), or \((4,8,9,12,15)\) with four emitters. Thus the later second visit of the shared prime cannot be charged injectively to these births.
- **NUMERICAL:** Two independent traversals enumerated 1,635 profiles across twelve parameter rows for complete first-\(4\) product histories.
- **PROVED, unconditionally:** If a core stream delivers \(m>5\), its next output is
  \[
  2+2[2\mid m]+U[3\mid m]+V[4\mid m]+Z[5\mid m]
  +\sum_{\substack{d\mid m\\d\ge6}}C(d),
  \]
  with counters evaluated at that delivery.
- Consequently, deliveries of multiples of \(12\) return to at least \(U+V+5\). They do not lie in a subpolynomial-width window above \(U\) when \(V\) is fast.
- For a delivered \(3p\), \(p>5\) prime, the exact output is \(U+2+C(p)+C(3p)\). The same stream has already delivered \(p\), so \(C(p)\ge1\).
- Similarly, a stream-delivered \(2p\) outputs at least \(6\), not \(5\). The unseen-\(p\) mechanism concerns an earlier delivery from another supplier.
- **PROVED about the proposed counting relaxation:** Even \(\Theta(\log u)\) arrivals per clock value in a window of width three can all land on composite integers. Average congestion does not imply congestion at primes.
- **NUMERICAL:** Independent generation through position \(500{,}002\) verified the recurrence and the unconditional identities listed below.
- The missing estimates remain a bound on actual supplier traffic and, for the proposed return argument, control of the residual divisor counters and the distribution of return targets.

**Choice of line — three-line justification.**  
I first tested the suggested immediate-return mechanism, because its exact formula could turn a fast clock into a same-horizon contradiction.  
I also tested shared-factor multiplicity, because an injective charge to later prime visits would directly constrain composite-\(4\) births.  
When these routes failed, I switched to proving the window bound and identifying explicit surviving relaxations, rather than assuming freshness or prime equidistribution.

## 1. Definitions, hypotheses, and scope

Use
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}.
\]
Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),
\]
so that
\[
a(t+1)=F_t(a(t))-1.
\]
Set
\[
U_N=C_N(3),\quad V_N=C_N(4),\quad Z_N=C_N(5),
\quad M_N=\max_{t\le N}a(t).
\]

The frozen counts are
\[
C_N(1)=3,\qquad C_N(2)=2\qquad(N\ge5).
\]
Consequently, the core streams have outputs
\[
3:\ j+2,\qquad 4:\ j+4,\qquad 5:\ j+2
\]
at inclusive own count \(j\).

I use the established recurrence of \(3,4,5,6\), and the prior conditional results identified below. I do not claim to reprove the analytic maximum theorem.

Under \(F_7\), the full emitter set is
\[
E=\{3,4,5\}\quad\text{or}\quad E=\{3,4,5,e\},
\]
with the restrictions recorded in ANS-051. Put \(h=|E|\) and \(f=4-h\). Sufficiently large primes have between \(h\) and four lifetime visits. Each has exactly one compulsory delivery from each emitter and at most \(f\) nonemitter deliveries.

For each fixed hypothetical \(F_7\) world, all eventual assertions below allow constants and thresholds depending on that world. Statements about local histories are explicitly statements about a relaxation, not constructions of the actual sequence.

The following prior conclusions remain available:

- Every fourth emitter has count \(o(U)\).
- Every branch except possibly \(E=\{3,4,5,14\}\) has \(M_N\le U_N^\alpha\) eventually for some \(\alpha<3\).
- In these subcubic branches, almost all births in a final fixed fraction of a fast \(4\)-clock are first visits to distinct-prime products with factor counts \((1,0)\).
- A fast \(4\)- or \(5\)-clock requires the supplier mass bound of ANS-063, Theorem 9.

None of the arguments below removes the exceptional \(14\)-branch.

## 2. The actual window for reusing a once-visited prime

### Theorem 1. A finite reuse bound — PROVED unconditionally

Fix a prime \(p\ge7\). Consider all source positions \(t\) satisfying:

1. \(a(t)=pq\), where \(q\ne p\) is an odd prime;
2. this is the first visit to \(pq\);
3. \(C_t(p)=1\) and \(C_t(q)=0\);
4. \(V_t>U_t\).

Then the number of these positions, over the entire sequence, is at most
\[
\boxed{P_{p+1}}.
\]
In particular, it is \(O(p\log p)\).

**Proof.** At such a position,
\[
a(t+1)=2+C_t(pq)+C_t(p)+C_t(q)=4.
\]

Suppose \(p\le U_t+2\). The \(3\)-stream has then delivered \(p\). Also,
\[
V_t+4>U_t+2\ge p,
\]
so the \(4\)-stream has delivered \(p\).

These are distinct arrivals. Since the current value is \(pq\), neither delivery can be the current occurrence of \(p\). Thus \(C_t(p)\ge2\), a contradiction. Therefore
\[
\boxed{U_t\le p-3.} \tag{1}
\]

The unconditional clock inequality is
\[
\pi(V_t)\le U_t+3.
\]
For completeness, every prime \(7\le r\le V_t\) has already been delivered by \(4\), and its first visit has already produced a \(3\). Excluding \(2,3,5\) gives the stated inequality.

Combining it with (1),
\[
\pi(V_t)\le p,\qquad V_t<P_{p+1}.
\]
Different counted births have different values of \(V_t\), because each is immediately followed by a new occurrence of \(4\). There are only \(P_{p+1}\) nonnegative integers below \(P_{p+1}\). ∎

### What this says about the proposed window

If one of these births occurs at \(3\)-clock \(u_0\), all subsequent counted births using the same \(p\) occur with
\[
u_0\le U_t\le p-3.
\]
Thus the remaining window contains at most \(p-2-u_0\) integer clock levels.

This is not an \(O(1)\) or \(O(\log p)\) window. Nor does it bound elapsed sequence time by the number of clock levels: many events can occur while \(U\) is unchanged.

The second-largest frontier reaching \(p\) is an **upper deadline** for the second visit of \(p\). The second visit can occur earlier, through a nonemitter arrival or another already advanced stream.

The theorem does not give the saving required for fast-clock exclusion. When \(p\) is of order \(U\), the bound already permits order \(U\log U\) births.

### The product lower bound is \(L_1L_2\), not \(L_1^2\)

At a birth with factor counts \((1,0)\), let \(L_1\ge L_2\) be the largest and second-largest arrival frontiers. Then
\[
p>L_2,\qquad q>L_1,
\]
and hence
\[
\boxed{pq>L_1L_2.} \tag{2}
\]

There is no deduction \(p>L_1\). The singly visited prime may have been delivered by the leading stream and still lie below its frontier.

For example, the inequalities permit
\[
U=100,\quad V=500,\quad Z=20,\quad p=103,\quad q=509.
\]
Here \(p>U+2\), \(q>V+4\), but
\[
pq=52427<(V+4)^2.
\]
This is an arithmetic illustration of the failed implication, not a constructed sequence state.

Accordingly, the justified fast-\(4\) lower bound remains
\[
M_N\gg U_NV_N\gg U_N^2\log U_N,
\]
as in ANS-063, lines 581–615. The stronger \(V_N^2\) lower bound in the request, is not established.

## 3. Complete first-\(4\) product histories

### 3.1 An exhaustive description of the local relaxation

Let \(x=pq\), with distinct sufficiently large primes. Suppose its first visit has factor counts \((1,0)\), so it outputs \(4\).

At its \(j\)-th visit put
\[
s_j=C(p)+C(q).
\]
Its output is exactly
\[
\boxed{y_j=2+j+s_j.} \tag{3}
\]

Let
\[
R=\mu(p)+\mu(q).
\]
For three emitters, \(R\in\{6,7,8\}\); for four emitters, \(R=8\).

The complete scalar histories in the relaxation are precisely the finite sequences satisfying:

1. \(s_1=1\) and \(1\le s_1\le\cdots\le s_\ell\le R\).
2. Every output \(2+j+s_j\) belongs to \(S_E=\bigcup_{e\in E}e\mathbb N\).
3. There are indices
   \[
   2\le j_1<\cdots<j_h\le\ell
   \]
   with
   \[
   s_{j_k}\ge2k.
   \]

The third condition represents the \(h\) compulsory product deliveries: before the \(k\)-th such delivery, each factor has received at least \(k\) compulsory arrivals.

A history may stop after all compulsory product deliveries. Remaining factor visits may occur afterwards. Requiring \(s_\ell=R\) would incorrectly discard valid projected histories.

These conditions are necessary for actual sufficiently late histories. They are also realizable as labelled local histories after choosing \(p<q\): distribute factor visits in balanced order, give both factors their compulsory labels in the same order, and place the \(k\)-th product label at \(j_k\). For \(R=7\), assign the optional fourth factor visit to \(p\); for \(R=8\), assign one to each factor. Each emitter then respects \(p<q<pq\).

This sufficiency concerns the stated local information. It does not supply predecessors for extra arrivals or enforce the numerical magnitudes of all emitter clocks.

### 3.2 Why the enumeration is finite — PROVED

After the first output \(4\), there are only \(R-1\) remaining factor events. A forbidden counter level can be passed without being an own output only by using a factor event.

Let \(b_R(E)\) be the \(R\)-th integer greater than \(4\) outside \(S_E\). Then
\[
\boxed{y_j<b_R(E)\quad\text{for every product output}.} \tag{4}
\]
Otherwise all \(R\) forbidden levels up to \(b_R(E)\) would have to be skipped using only \(R-1\) factor events.

Only finitely many forbidden values are involved. Under \(F_7\), choose the cutoff after their last occurrences. This avoids the invalid assumption that the entire sequence eventually lies in \(S_E\).

Equations (3)–(4) and the three conditions above give a finite, exhaustive specification of every output list in this relaxation.

### 3.3 Enumeration results — NUMERICAL

A recursive visit enumeration and an independent counter-level traversal agreed on every row.

| Emitters | \(R\) | Profiles | Profiles avoiding both \(5,6\) | Largest output barrier \(b_R(E)\) |
|---|---:|---:|---:|---:|
| \(3,4,5\) | 6 | 17 | 3 | 19 |
| \(3,4,5\) | 7 | 57 | 5 | 22 |
| \(3,4,5\) | 8 | 147 | 15 | 23 |
| \(3,4,5,11\) | 8 | 285 | 26 | 29 |
| \(3,4,5,13\) | 8 | 225 | 32 | 29 |
| \(3,4,5,14\) | 8 | 223 | 32 | 26 |
| \(3,4,5,17\) | 8 | 239 | 22 | 26 |
| \(3,4,5,19\) | 8 | 178 | 11 | 26 |
| \(3,4,5,22\) | 8 | 75 | 8 | 26 |
| \(3,4,5,23\) | 8 | 65 | 8 | 26 |
| \(3,4,5,e\), admissible \(e\ge26\) | 8 | 62 | 8 | 23 |

The last row follows because no output reaches \(23\), so an additional emitter \(e\ge26\) cannot affect any allowed output. The program separately checked representatives \(26\) and \(29\), giving twelve executed parameter rows and 1,635 stored profiles. Profiles in different parameter rows need not be distinct.

For \(h=3,R=6\), the complete output lists are:

```text
4,5,6,8,9,10,12,15,16,18
4,5,6,8,9,10,15,16
4,5,6,8,9,12,15
4,5,6,8,9,12,15,16
4,5,6,8,10,12,15
4,5,6,8,10,12,15,16
4,5,6,9,10,12,15
4,5,6,9,10,12,15,16
4,5,8,9,10,12,15
4,5,8,9,10,12,15,16
4,6,8,9,10,12,15
4,6,8,9,10,12,15,16
4,6,9,12
4,6,10,12
4,8,9,12
4,8,10,12
4,9,10,12
```

Every profile and its complete output list for all parameter rows is stored in `histories065.json`. The finite specification in §3.1 is independent of that artifact.

### 3.4 Arbitrarily many products can share one factor — PROVED in the labelled relaxation

For every integer \(K\ge1\), there is a labelled local history of
\[
p,q_1,\ldots,q_K,\quad x_i=pq_i
\]
in which all \(K\) products are born while \(C(p)=1\) and \(C(q_i)=0\).

Choose primes with
\[
p<q_1<\cdots<q_K<pq_1.
\]
For example, choose the \(q_i\) in a sufficiently large interval \((Q,2Q)\), with \(Q>p>2\).

Let \(A,B,C\) be the three emitter labels. Perform:

1. \(p_A\).
2. All extra product births \((x_i)_*\).
3. All \((q_i)_A\).
4. \(p_B\), then all \((q_i)_B\).
5. All \((x_i)_A\), then all \((x_i)_B\).
6. \(p_C\), all \((q_i)_C\), then all \((x_i)_C\).

For each emitter, its displayed deliveries are in increasing numerical order:
\[
p,\ q_1,\ldots,q_K,\ x_1,\ldots,x_K.
\]
Every product has
\[
s=(1,4,4,6),\qquad y=(4,8,9,12).
\]

With a fourth label \(D\), append \(p_D\), all \((q_i)_D\), and all \((x_i)_D\). Every product then has
\[
s=(1,4,4,6,8),\qquad y=(4,8,9,12,15).
\]

All displayed product outputs belong to the core emitter multiples.

Thus the one later second visit of \(p\), which produces one \(4\), can be associated with arbitrarily many earlier product births in this relaxation. It cannot pay for those births injectively.

The actual clock bound in Theorem 1 is additional information omitted by this relaxation. Neither result constructs the required global suppliers.

## 4. Exact two-step returns from a core stream

### Theorem 2. The return identity — PROVED unconditionally

Suppose \(a(t)=e\in\{4,5\}\), \(t\) is beyond the initial exceptions, and
\[
m=a(t+1)>5.
\]
Evaluate all counters below at \(t+1\). Put
\[
R(m)=\sum_{\substack{d\mid m\\d\ge6}}C_{t+1}(d).
\]
Then
\[
\boxed{
a(t+2)=
2+2[2\mid m]+U_t[3\mid m]+V_t[4\mid m]+Z_t[5\mid m]+R(m).
} \tag{5}
\]

**Proof.** Split the divisor sum \(F_{t+1}(m)-1\) into divisors \(1,2,3,4,5\) and those at least \(6\). The contributions from \(1,2\) are \(3\) and \(2[2\mid m]\). Since \(m>5\), the counts of \(3,4,5\) do not change between \(t\) and \(t+1\). ∎

The term \(R(m)\) includes \(C_{t+1}(m)\), so \(R(m)\ge1\). It is a sum of **weighted** divisor counts, not a quantity bounded merely by \(\tau(m)\).

### 4.1 The exact distribution of core contributions

Each core stream delivers consecutive integers. Over any \(B\) consecutive delivered values, each residue class modulo \(60\) occurs \(B/60+O(1)\) times.

Thus the core-clock part of (5) has the following exact residue-class distribution:

| Divisibility by \(3,4,5\) | Residues modulo \(60\) | Core contribution |
|---|---:|---|
| None | 24 | \(0\) |
| \(3\) only | 12 | \(U_t\) |
| \(4\) only | 8 | \(V_t\) |
| \(5\) only | 6 | \(Z_t\) |
| \(3,4\), not \(5\) | 4 | \(U_t+V_t\) |
| \(3,5\), not \(4\) | 3 | \(U_t+Z_t\) |
| \(4,5\), not \(3\) | 2 | \(V_t+Z_t\) |
| All three | 1 | \(U_t+V_t+Z_t\) |

The clocks are evaluated at each individual delivery. The table does not freeze them over the block.

In particular,
\[
12\mid m\quad\Longrightarrow\quad
\boxed{a(t+2)\ge U_t+V_t+5}, \tag{6}
\]
and
\[
15\mid m\quad\Longrightarrow\quad
\boxed{a(t+2)\ge U_t+Z_t+3}. \tag{7}
\]

Therefore, in a fast-\(4\) block, multiples of \(12\)—one twelfth of all delivered values—cannot belong to a window
\[
[U_t+2,\ U_t+L_t]
\]
when \(L_t=o(V_t)\). Of the one-third of delivered values divisible by \(3\), at most one-quarter of all deliveries remain eligible after this exclusion alone.

For a fast \(5\)-clock, excluding multiples of \(15\) leaves at most \(4/15\) of all deliveries. If both clocks are fast, excluding both \(4\)- and \(5\)-divisibility leaves at most \(1/5\).

These are only eligibility bounds. The remaining residual \(R(m)\) can still be large. No matching narrow-window lower bound follows.

### 4.2 Delivered \(3p\), \(5p\), and \(2p\)

Let \(p>5\) be prime. At a core-stream delivery of \(rp\), the same stream has already delivered \(p\), because \(p<rp\). Therefore
\[
C(p)\ge1.
\]

The exact formulas are
\[
\boxed{3p\longmapsto U+2+C(p)+C(3p)\ge U+4,} \tag{8}
\]
\[
\boxed{5p\longmapsto Z+2+C(p)+C(5p)\ge Z+4,} \tag{9}
\]
and
\[
\boxed{2p\longmapsto4+C(p)+C(2p)\ge6.} \tag{10}
\]

Thus the request’s “\(3p'\) with \(p'\) prime unseen” does not occur at the delivery of \(3p'\) by that same stream.

If \(C(p)=C(3p)=1\), the output in (8) is exactly \(U+4\). But neither equality can simply be assumed. The prime may have another arrival, and the product may have been visited before the stream reaches it.

Likewise, an unseen-\(p\) first visit to \(2p\) does output \(5\), but it must precede this stream’s delivery of \(p\). It is a separate supplier event, not the stream-delivered \(2p\) event.

Finally, delivered primes need not output \(3\): their output is
\[
C(p)+2.
\]
The clock inequality counts their first visits, wherever those first visits occurred.

### 4.3 Being beyond the \(3\)-frontier does not imply freshness

An actual early example is
\[
a(15)=4,\qquad a(16)=7,\qquad a(17)=4.
\]
At position \(16\),
\[
U=3,\quad V=3,\quad 7>U+2=5,
\]
but this is already the second visit to \(7\).

This refutes the general implication “beyond the \(3\)-frontier, therefore fresh.” It does not by itself refute a separately proved eventual statement under a hypothetical fast-clock regime. No such eventual freshness theorem was obtained here.

## 5. Why window congestion does not imply prime overload

### 5.1 The exact prime-slot inequality — PROVED under \(F_7\)

Consider any selected set \(\mathcal T\) of sufficiently late core-stream source positions whose delivered intermediate values lie outside \(E\). Define
\[
D(n)=\#\{t\in\mathcal T:a(t+2)=n\}.
\]
For every sufficiently large prime \(n\),
\[
\boxed{D(n)\le f=4-|E|.} \tag{11}
\]
Indeed, each counted arrival at \(n\) has a nonemitter predecessor. The \(h\) compulsory emitter arrivals already occupy \(h\) of its at most four lifetime slots.

Hence, for every finite prime set \(\mathcal P\),
\[
\sum_{n\in\mathcal P}D(n)\le f|\mathcal P|. \tag{12}
\]

To obtain a contradiction, one needs a lower bound violating (12). A lower bound on the total number of arrivals in an interval does not provide that.

### 5.2 An explicit narrow-window relaxation — PROVED

For every integer \(u\ge100\), prescribe
\[
b_u=\lfloor\log u\rfloor
\]
arrivals, all at
\[
n(u)=3\left\lceil\frac{u+4}{3}\right\rceil.
\]
Then
\[
4\le n(u)-u\le6,
\]
so all arrivals lie in a window of width three immediately above \(u\). Every target is composite.

For an interior multiple \(n=3k\), its contributing clock values are
\[
u=3k-6,\ 3k-5,\ 3k-4.
\]
Its total load is therefore
\[
D(3k)=3\log(3k)+O(1),
\]
while
\[
D(p)=0
\]
for every prime \(p\).

Thus this relaxation has:

- \(\Theta(\log u)\) arrivals per unit clock advance;
- a uniformly bounded-width return window;
- growing loads at occupied integers;
- no prime-slot violation, even when \(f=0\).

It is not a recurrence trajectory. It proves that the averaging inference in the request, is insufficient even after granting a much narrower window than requested.

The divisor expression in (5) is arithmetic and history-dependent. There is no established independence or equidistribution principle allowing its outputs to be treated as uniformly distributed integers.

### 5.3 What the \(3p\) subfamily contributes

Even if one could establish the favorable conditions
\[
C(p)=C(3p)=1
\]
for every selected \(3p\), the number of candidate \(3p\) values up to a fast frontier \(D\) is only
\[
\pi(D/3)+O(1)=O(D/\log D).
\]
At \(D\asymp U\log U\), this is \(O(U)\), not \(\Theta(U\log U)\).

Therefore this clean subfamily cannot by itself justify the proposed \(\Theta(\log U)\) return multiplicity per unit \(U\). Obtaining that traffic requires a much broader family of multiples of \(3\), precisely where the uncontrolled residual divisor counts reappear.

## 6. Suppliers, fast \(5\), and the terminal obstruction

### 6.1 The supplier counter and occupancy correction

If
\[
a(t-1)=y,\qquad a(t)=x=pq,
\]
then
\[
\boxed{F_{t-1}(y)=x+1.} \tag{13}
\]
This is the supplier’s **total divisor counter**, not necessarily its own counter \(C_{t-1}(y)\).

The occupancy estimate applies as
\[
\boxed{2x\le t-1+\tau(y)^2.} \tag{14}
\]
The divisor function is evaluated at the supplier \(y\), not at the semiprime target \(x\).

Under the established polynomial bounds relating the horizon to \(U\), the error can be subpolynomial in \(U\). But the justified target-size lower bound is (2), giving order \(UV\), not automatically \(V^2\). This still fits the available time bounds.

### 6.2 The joint return estimate remains insufficient

For the selected supplier family \(\mathcal Y\), put
\[
X_y=\min(M_N,F_N(y)-1),\qquad W=\sum_{y\in\mathcal Y}X_y.
\]
The established joint return inequality is
\[
K\le
\sum_{y\in\mathcal Y}b_G(X_y)
+\frac{\mathcal H_{G,N}}Q\,W
+A_N(Q). \tag{15}
\]
The occupancy term occurs once globally.

ANS-063 proves that a fast core clock requires
\[
W\gg U(\log U)^2.
\]
The present calculations give neither a contradictory upper bound for \(W\) nor a sufficiently small bound for the occupancy term in (15).

In particular, replacing the two-step outputs by a presumed narrow window is invalid by §4. Replacing window occupancy by prime occupancy is invalid by §5.

### 6.3 A fast \(5\)-clock has different birth classes

The shorthand in the request, should not be applied to both fast clocks.

In the subcubic fast-\(5\) regime treated in ANS-063, lines 627–656, the surviving principal classes include:

- first visits to odd \(pq\) with factor counts \((2,0)\) or \((1,1)\);
- first visits to \(2p\) with \(p\) unseen;
- first visits to \(2pq\) with the odd factors unseen.

The \(2p\) exception remains genuine. Its early birth and its later delivery by the \(5\)-stream are different events; equation (10) concerns the latter.

The same obstacles therefore remain for fast \(5\): overlapping core-divisor contributions, possibly repeated intermediate values, and no established lower bound on prime return targets.

### 6.4 Terminal births are still unbounded sufficiently

For clarity about endpoints, let \(H\) be an arrival horizon and let \(D_H\) be the largest emitter frontier whose deliveries have occurred by \(H\). In the three-emitter branch, let \(A_0(H)\) count primes above \(D_H\) already visited by \(H\), and let \(B_3(H)\) count composite predecessors of \(3\) through source horizon \(H\). Then the established accounting has the form
\[
\boxed{
U_{H+1}=\pi(D_H)+A_0(H)+B_3(H)+O(1).
} \tag{16}
\]

Here \(A_0\) is the current advance backlog, not the cumulative number of advance births.

Even if the fast-clock issue were resolved by proving \(\pi(D_H)=o(U)\), one would still need to control
\[
A_0(H)+B_3(H).
\]
This answer does not supply that terminal estimate.

## 7. Line-specific assessment

| Location | Verdict | Reason and repair |
|---|---|---|
| the request: first-\(4\) product with counts \((1,0)\) | **CORRECT** | Its output is \(2+1+1=4\); the unseen factor lies beyond every already delivered frontier. |
| Lines 19–20: supplier has counter \(x+1\) | **CORRECT with clarification** | The counter is \(F(y)\), not necessarily \(C(y)\); see (13). |
| Lines 22–26: charge births to the visited factor’s later visits | **GAP** | Factors need not be distinct. Theorem 1 gives \(O(p\log p)\); §3.4 gives arbitrary sharing in the labelled relaxation. No injective charge was found. |
| Line 26: second visit comes when the second frontier reaches \(p\) | **GAP if interpreted as equality** | This is an upper deadline. An extra arrival may cause the second visit earlier. |
| Lines 31–35: fast \(4\) supplies first prime visits and leaves \((1-c)U\) terminals | **GAP as stated** | The clock inequality is valid, but some delivered primes may already have appeared. Exact accounting retains advance backlog, and \(V\) must control the largest frontier to identify its frontier contribution. |
| Lines 36–37: prime predecessors are negligible “unless \(Z\) is also fast” | **CORRECT conclusion, unnecessary qualification** | Prime-produced \(4\)'s number at most \(U+O(1)\), regardless of \(Z\). They are negligible whenever \(V\gg U\). |
| Lines 39–42: \(pq>V^2\) | **GAP** | The visited factor exceeds the second frontier, not the first. The valid bound is \(pq>L_1L_2\). |
| Lines 41–42: occupancy error \(\tau^2\) | **CORRECT after specifying the source** | The error is \(\tau(y)^2\), with \(y\) the supplier. |
| Lines 44–47: beyond the \(3\)-frontier means fresh | **WRONG as a general implication** | The actual prefix example in §4.3 disproves the implication. An eventual fast-regime version remains unproved. |
| Lines 46 and 62: stream-delivered \(2p\) or \(3p\) with \(p\) unseen | **WRONG for that same stream delivery** | The stream has already delivered \(p<2p<3p\). Equations (8)–(10) give the corrected outputs. |
| Lines 51–56: one-third of all returns lie in a subpolynomial window above \(U\) | **WRONG as asserted** | Multiples of \(12\) contribute \(V\) as well as \(U\); residual weighted divisor counters are also uncontrolled. |
| Lines 57–60: growing average load forces excess visits at primes | **GAP** | The explicit width-three relaxation in §5.2 has growing composite loads and zero prime load. |
| ANS-063, lines 599–615: \(pq\gg UV\) | **CORRECT** | This preserves the distinction between first and second frontiers. |
| ANS-063, lines 620–625: histories \((4,8,9,12)\) and its extension | **CORRECT** | §3.4 strengthens the witness to arbitrarily many products sharing one factor in the labelled relaxation. |

## 8. Numerical verification and reproducibility

### Actual sequence — NUMERICAL

An independent implementation generated positions
\[
1,\ldots,500{,}002
\]
by factoring each current value and summing its actual divisor counters. A separate literal evaluation of the defining eligible-history count checked source positions \(2,\ldots,2000\).

At the final horizon,
\[
(U,V,Z,C(6),C(7),M)
=(2108,1715,1549,1481,1432,35432).
\]

| Check | Executed instances |
|---|---:|
| Literal defining recurrence | 1,999 |
| Strict increase of repeated-source outputs | 481,535 |
| Exact parity/visit formula | 499,996 |
| \(\pi(V)\le U+3\) | 499,995 |
| Exact core-stream return identity (5) | 3,260 |
| Prime intermediate-value output formula | 505 |
| Multiple-of-\(12\) lower bound | 272 |
| Multiple-of-\(15\) lower bound | 217 |
| Stream-delivered \(2p\) formula | 280 |
| Stream-delivered \(3p\) formula | 196 |
| Stream-delivered \(5p\) formula | 125 |

Among the checked deliveries with intermediate value greater than \(5\):

| Stream | Deliveries | Fresh | Previously visited |
|---|---:|---:|---:|
| \(4\) | 1,714 | 2 | 1,712 |
| \(5\) | 1,546 | 0 | 1,546 |

These statistics concern the actual finite prefix, not a hypothetical asymptotic fast-clock regime.

There were **zero composite predecessors of \(4\)** in this prefix. Thus the hypothetical first-\(4\) birth theorem was not exercised by actual composite examples. Its proof is given in §2; the local mechanisms received separate nonvacuous checks.

### Finite relaxations — NUMERICAL

- Two independent traversals agreed on all twelve history parameter rows, containing 1,635 profiles.
- Shared-factor labelled histories were checked for
  \[
  K\in\{1,2,3,10,100,1000\},\qquad h\in\{3,4\}.
  \]
- The width-three congestion construction was checked for
  \[
  100\le u\le100000.
  \]
  It produced 1,004,974 arrivals at 33,301 composite targets, with zero prime targets.

The general validity of the shared-factor and congestion constructions follows from the written proofs, not from these finite ranges.

Programs and outputs were written only in the designated working folder:

- `check065.py`, `checks065.json`, `check065.stdout`;
- `histories065.py`, `histories065.json`, `histories065.stdout`;
- `relaxations065.py`, `relaxations065.json`, `relaxations065.stdout`.


## 9. Prior-work search and remaining limitation

Searches were performed on **2026-12-06**, within the observed interval **16:52:06–16:57:46 JST**. Both endpoints were read using `TZ=Asia/Tokyo date`.

The search covered:

- exact-identifier searches for `A384336`, including its [OEIS entry](https://oeis.org/A384336), which supplies the recurrence and states the general recurrence conjecture;
- arXiv-directed and exact-identifier searches, which returned no relevant arXiv result in the results inspected;
- searches combining `A384336` with `the-omega-institute/trureturing`, plus inspection of that repository’s homepage; these did not locate a relevant result, but were not an exhaustive repository-code search;
- Left to Solve pull-request searches and inspection of [PR #154358](https://github.com/lefttosolve2/open-math-agents/pull/154358), whose displayed description is a reduction to prime multiplicities.

Direct retrieval of PR #195846 failed through the web tool, so its proof contents were not reviewed. No conclusion about that proof is drawn here.


**Remaining limitation:** The proven window bound is too weak to exclude the required composite births. The exact return formula supplies no narrow-window lower bound, and even a narrow-window count would need an additional arithmetic distribution theorem to force prime overload. Neither the fast-clock obstruction nor the subsequent terminal-birth obstruction is resolved.