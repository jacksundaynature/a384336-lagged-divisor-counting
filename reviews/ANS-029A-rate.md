> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §2.3, §4.1–§4.3, (16), §5.2 (18)–(23), §6.3–§6.4 and §7.2 were checked by Claude (`ANS-032-claude-referee-of-ANS-029-031.md`): correct, several statements given the earlier input V ∼ √U. **All other sections have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# ANS-029A — Prime adjunction, exceptional branches, and delivery budgets

**The main target remains unresolved:** I have not excluded \(W_2\), proved that \(5\) recurs, or proved closedness for all sufficiently separated squarefree integers.

The principal results are:

- **PROVED:** the principal exceptional branches have arbitrarily deep extensions in the local language used in ANS-027A. Thus iterating that language alone cannot eliminate them.
- **PROVED under \(W_2\):** among odd semiprimes \(m\le X\) whose prime factors exceed a fixed cutoff, only \(O(X^{1/4})\) are not closed.
- **PROVED under \(W_2\):** every sufficiently large ordinary prime \(p\), meaning \(\mu(p^2)=2\), also satisfies \(\mu(p^3)=2\).
- **PROVED under \(W_2\):**
  \[
  C_N(6),C_N(9)
  \le(1+o(1))\frac{U_N\log U_N}{\log\log U_N},
  \]
  with corresponding bounds for \(8,12,16,3p,4p\) below.
- **PROVED under \(W_2\):** a predecessor supplying either early extra visit of an exceptional \(p^2\) or \(pq\) must eventually satisfy
  \[
  \Omega(y)>\sqrt{\log U}.
  \]
- **NUMERICAL:** complete small local languages were enumerated, comprising 66,902 distinct labeled words. Explicit extension constructions were independently replayed through six successive prime adjunctions.

**Not completed:** exhaustive three-adjunction languages for every descendant branch and every relative ordering of all prime parameters. The exhaustive search reached its stated state limit in the larger cases. The arbitrary-depth constructions below establish nonemptiness for the principal branches without claiming such exhaustive enumeration.

## 1. Definitions, inputs, and corrections to the proposed bookkeeping

Write
\[
C_t(x)=\#\{i\le t:a(i)=x\},\qquad
\mu(x)=C_\infty(x),\qquad
U_t=C_t(3),\quad V_t=C_t(4),
\]
and
\[
S=3\mathbb N_{>0}\cup4\mathbb N_{>0}.
\]

The defining identity is
\[
a(t+1)=F_t(a(t))-1,\qquad
F_t(y)=\sum_{d\mid y}C_t(d).
\tag{1}
\]

After the initial prefix,
\[
C_t(1)=3,\qquad C_t(2)=2.
\]
Thus, at the \(j\)-th visit to \(x\ge5\),
\[
a(t+1)=\beta_x+j+R_x(t),
\quad
\beta_x=
\begin{cases}
2,&x\text{ odd},\\
4,&x\text{ even},
\end{cases}
\quad
R_x(t)=\sum_{\substack{d\mid x\\3\le d<x}}C_t(d).
\tag{2}
\]

A value \(m\ge5\) is **closed** if \(\mu(m)=2\). Its two occurrences are then precisely its compulsory arrivals \(A(m)\) and \(B(m)\), supplied by \(3\) and \(4\).

I use the following previously established conditional inputs:

| Input under \(W_2\) | Reference |
|---|---|
| Every fixed value outside \(S\) eventually disappears; sufficiently large primes are closed | ANS-027A, lines 72–84 |
| The square and semiprime scalar classifications | ANS-027A, lines 86–128 |
| \(V=o(U)\) and the resulting ordering \(A(kr)<B(r)\), for fixed \(k\) and sufficiently large \(r\) | ANS-027A, lines 130–203 |
| \(\mu(2p)=2\), \(\mu(pq)\in\{2,6\}\) for sufficiently large primes | ANS-027A, Theorem 4, beginning at line 205 |
| The separated three-factor tables | ANS-027A, lines 261–329 |
| \(V_N\sim\sqrt{U_N}\) | ANS-010-W2-a384336, Theorem 3, beginning at line 164 |

The last input is stronger than the stream separation used in ANS-027A. Its proof combines the unfinished-prime-pair count, the exceptional-square count, and the prime number theorem.

Several distinctions in the request matter:

| Requested step | Verdict and repair |
|---|---|
| the request: variable proper divisors have exactly their A-visit | **CORRECT when those divisors are closed. GAP when iterated without that hypothesis.** \(V=o(U)\) excludes their B-visits before the relevant A-sweep; it does not exclude E-visits. |
| Line 19: at a B-arrival all variable proper divisors are complete | **GAP in general.** This holds for closed proper divisors, or when their B-arrivals are known to be their last visits. A proper divisor may have an E-visit after its B-arrival. |
| Lines 21–23: a predecessor has “counter \(pq+1\)” | **CORRECT for \(F_t(y)\), not for \(C_t(y)\).** Equation (1) constrains a divisor sum. |
| Lines 40–42: count every already visited closed \(2p,pq\) toward both \(C(6)\) and \(C(8)\) | **WRONG as a time-indexed inference.** Their A-arrivals output \(6\); their B-arrivals output \(8\). The latter lower bound uses the B-frontier. |
| Lines 43–44: separated-family tables immediately give the stated Landau-order lower bounds | **GAP.** Arbitrary thresholds depending on fixed smaller factors do not supply the required uniform counting range. |
| Line 45: sum fixed-\(k\) conclusions over all \(k\) | **GAP.** Uniformity in \(k\), parameter thresholds, and error terms is required. |

These are repairs to the proposed argument, not counterexamples to \(W_2\).

## 2. The exact adjunction language and a closedness criterion

### 2.1 General finite transition system

Fix \(x\notin S\), including the lifetime counts of all divisors of \(x\). Choose a new prime \(r\) sufficiently large that:

1. all visits to the fixed divisors have finished before any visit to a value divisible by \(r\);
2. the required finite forbidden-output cutoff has passed;
3. \(A(xr)<B(r)\).

List
\[
D(x)=\{d_1<\cdots<d_n\},\qquad d_1=1,\ d_n=x.
\]
The variable nodes are \(d_i r\).

A state is
\[
(c_1,\ldots,c_n;\alpha,\beta),
\]
where \(c_i\) counts visits to \(d_i r\), and \(\alpha,\beta\) record the completed initial portions of the two streams. Define
\[
b_i=\sum_{e\mid d_i}\mu(e)-1.
\]

A visit to node \(i\), using counts before the increment, emits
\[
y=b_i+1+\sum_{d_j\mid d_i}c_j.
\tag{3}
\]
It is allowed only if \(y\in S\), and has one of the following labels:

- \(A\): \(i\) is the next A-node;
- \(B\): the entire A-sweep is complete and \(i\) is the next B-node;
- \(E\): \(i>1\).

Terminal states complete both streams and satisfy the stipulated proper-node lifetime restrictions. E-visits after B are permitted.

This is a **relaxation** of the actual sequence: E-suppliers are not constructed.

If the total proper-variable count is bounded by \(M\), the target count is at most
\[
2(M+1).
\tag{4}
\]
Indeed, for each fixed proper-divisor count, target outputs are consecutive integers, and \(S\) contains no run of three consecutive integers. Recursive use of (4) makes the language finite.

### 2.2 Scalar language when every variable proper divisor is closed

Let there be \(k\) such divisors, with total current count \(D\). Then
\[
D=0,1,\ldots,2k,\qquad
D(A)=k,\quad D(B)=2k,
\]
and the target’s \(j\)-th output is
\[
b+j+D.
\tag{5}
\]

The complete scalar transition rules are:

- increase \(D\) by one, except that \(D=k\) cannot be left before A;
- make an E-visit whenever (5) belongs to \(S\);
- make A at \(D=k\);
- make B at \(D=2k\), after A;
- terminate after B, allowing any admissible E-continuation.

The independently computed small languages reproduce ANS-027A:

| \((b,k)\) | Number of labeled words | Possible lengths |
|---|---:|---|
| \((8,3)\) | 2 | \(2,4\) |
| \((9,3)\) | 0 | none |
| \((12,3)\) | 5 | \(2,3,6\) |
| \((6,2)\) | 1 | \(2\) |
| \((8,2)\) | 3 | \(3,4\) |
| \((9,2)\) | 3 | \(2,3\) |

### 2.3 PROVED: the all-closed scalar criterion

Suppose all nontrivial fixed divisors, including \(x\), are closed, and all variable proper divisors are closed. Put
\[
d=\tau(x).
\]
Then
\[
b=2d,\qquad k=d-1.
\tag{6}
\]

For this scalar language,
\[
\boxed{\mathcal L(2d,d-1)=\{A,B\}\quad\Longleftrightarrow\quad d=1\text{ or }3.}
\tag{7}
\]

Here \(\{A,B\}\) means the single two-visit labeled word.

**Proof.** The two-visit word always exists, with outputs
\[
3d_A,\qquad4d_B.
\]

For \(d=1\), only \(3_A,4_B\) is possible. For \(d=3\), direct substitution gives only \(9_A,12_B\).

Every other \(d\) has an alternative:

- If \(d\equiv2\pmod3\), append \(4d+1_E\) after B.
- If \(d\equiv1\pmod3\), \(d\ge4\), use
  \[
  3d_A,\ (4d-1)_E,\ (4d)_E,\ (4d+2)_B,
  \]
  at proper counts
  \[
  d-1,\quad2d-3,\quad2d-3,\quad2d-2.
  \]
- If \(3\mid d\), \(d\ge6\), use three E-visits before A. For even \(d\), their outputs and proper counts are
  \[
  (2d+3,2),\quad(2d+4,2),\quad(2d+6,3).
  \]
  For odd \(d\), use
  \[
  (2d+2,1),\quad(2d+3,1),\quad(2d+6,3).
  \]
  Follow these by
  \[
  (3d+3)_A,\qquad(4d+3)_B.
  \]
  All outputs belong to \(S\), and all prescribed counts are in order. ∎

This identifies the obstruction to the proposed induction. For squarefree fixed \(x\), \(\tau(x)\) is a power of two. Already \(\tau(x)=4\) has the alternative
\[
12_A,15_E,16_E,18_B.
\]

The case \(\tau(x)=2\) is closed only after using the additional adjunction argument that eliminates its three-visit branch. Equation (7) alone does not do that.

## 3. Exceptional branches have arbitrarily deep local extensions

### 3.1 Complete additional small languages

The following are **NUMERICAL exhaustive results for (3)**. Prime labels represent divisor posets and separation order, not actual primes at which \(W_2\) was simulated.

In the square rows, \(s=\mu(p^2)\), \(h=\mu(p^2q)\), and the target is \(p^2qr\). In the semiprime rows, \(\mu(pq)=6\), \(h=\mu(pqr)\), and the target is \(pqrs\).

| Fixed branch | Reachable states | Terminal profiles | Distinct target words | Target lengths |
|---|---:|---:|---:|---|
| \(s=4,h=3\) | 384 | 29 | 466 | \(4\)–\(16\) |
| \(s=4,h=4\) | 360 | 29 | 313 | \(3\)–\(15\) |
| \(s=5,h=2\) | 313 | 26 | 267 | \(2\)–\(12\) |
| \(s=5,h=3\) | 223 | 17 | 153 | \(4\)–\(11\) |
| \(h=2,\ \mu(pq)=6\) | 2,780 | 110 | 20,737 | \(2\)–\(18\) |
| \(h=3,\ \mu(pq)=6\) | 2,358 | 94 | 11,982 | \(3\)–\(17\) |
| \(h=6,\ \mu(pq)=6\) | 2,804 | 112 | 17,878 | \(2\)–\(20\), \(22,23\) |
| \(\mu(2pq)=4\), other nontrivial fixed divisors closed | 1,792 | 60 | 7,553 | \(3\)–\(16\), \(18,19\) |
| \(\mu(pqr)=4\), other nontrivial fixed divisors closed | 1,792 | 60 | 7,553 | \(3\)–\(16\), \(18,19\) |

The last two languages are isomorphic.

No row is empty. Complete word lists are retained in `word_results.json`.

### 3.2 PROVED: seven explicit extension towers

The following table gives target words after one, two, and three successive prime adjunctions. The constructions extend to **every finite depth**, not merely the displayed three.

| Seed profile | One added prime | Two added primes | Three added primes |
|---|---|---|---|
| \(\mu(p^2)=4\) | \(9_E,12_A,15_E,16_B\) | \(21_E,24_A,30_E,32_B\) | \(45_E,48_A,63_E,64_B\) |
| \(\mu(p^2)=5\) | \(12_A,15_B\) | \(21_A,27_B\) | \(39_A,51_B\) |
| \(\mu(pq)=6\) | \(16_A,20_B\) | \(28_A,36_B\) | \(52_A,68_B\) |
| \(\mu(2pq)=4\), proper nontrivial divisors closed | \(24_E,27_A,33_E,36_B\) | \(51_E,54_A,69_E,72_B\) | \(105_E,108_A,141_E,144_B\) |
| \(\mu(pqr)=4\), proper nontrivial divisors closed | same | same | same |
| \(\mu(pq)=6,\ \mu(pqr)=6\), other proper nontrivial divisors closed | \(32_A,40_B\) | \(56_A,72_B\) | \(104_A,136_B\) |
| \(\mu(pq)=6,\ \mu(pqr)=3\), other proper nontrivial divisors closed | \(27_E,30_A,36_E,39_B\) | \(54_E,57_A,72_E,75_B\) | \(108_E,111_A,144_E,147_B\) |

Every auxiliary prime is chosen larger than the product of all previously fixed factors. Relabeling the auxiliary primes gives every permutation of this successive separation order.

Here is a proof that includes proper-node compatibility.

#### Towers with two visits at every new node

For a fixed divisor \(d\), define its excess
\[
\Delta(d)=\sum_{\substack{e\mid d\\e>1}}(\mu(e)-2).
\]
If all newly adjoined nodes are assigned multiplicity two, their compulsory outputs are
\[
3\tau(d)+\Delta(d),\qquad4\tau(d)+\Delta(d).
\tag{8}
\]

For a node involving additional previously adjoined primes, \(\tau(d)\) is multiplied by a power of two, while the relevant original excess stays unchanged.

- For the \(\mu(p^2)=5\) seed, \(\Delta=3\) exactly when \(p^2\mid d\); then \(3\mid\tau(d)\). Both outputs in (8) are multiples of three.
- For the \(\mu(pq)=6\) seed, \(\Delta=4\) exactly when \(pq\mid d\); then \(4\mid\tau(d)\). Both outputs are multiples of four.
- For the seed \(\mu(pq)=\mu(pqr)=6\), the possible nonzero excesses are \(4,8\), again at nodes whose divisor counts are multiples of four.

All other nodes have the ordinary outputs \(3\tau(d),4\tau(d)\). Therefore complete A- and B-sweeps with no E-visits construct these towers at every depth.

#### The \(\mu(p^2)=4\) tower

Assign multiplicity four to every new node divisible by \(p^2\), and multiplicity two to every other new node.

For a fixed multiplier \(d\) divisible by \(p^2\), let \(h\) count its auxiliary prime factors and set
\[
s=4\cdot2^h.
\]
Then
\[
b=2s,\qquad D_A=s-2,\qquad D_B=2s-4.
\]

Use:

- an E-visit at \(D_A-2\), output \(3s-3\);
- A, output \(3s\);
- if \(h\) is even, an E-visit at \(D_B\), output \(4s-1\);
- if \(h\) is odd, an E-visit at \(D_B-1\), output \(4s-2\);
- B, output \(4s\).

All outputs lie in \(S\).

These placements are simultaneously realizable. The two largest proper multipliers of \(d\) are not divisible by \(p^2\), since every auxiliary prime exceeds the fixed seed. Insert the first E-visit immediately before the penultimate proper A-arrival. Insert the second immediately before the target B-arrival, or before the last proper B-arrival, according to the parity of \(h\). Proper exceptional nodes have already reached the required states.

#### The rank-three multiplicity-four towers

Let the seed \(x\) have three distinct prime factors, possibly including \(2\), with \(\mu(x)=4\) and all other nontrivial fixed divisors closed.

Assign multiplicity four to every new node divisible by \(x\), and two elsewhere. For such a node put
\[
s=9\cdot2^h.
\]
Again
\[
b=2s,\qquad D_A=s-2,\qquad D_B=2s-4.
\]
The word is
\[
(3s-3)_E,\quad(3s)_A,\quad(4s-3)_E,\quad(4s)_B.
\tag{9}
\]
The E-visits occur two proper visits before A and B, respectively. The two last proper multipliers are ordinary, so the same insertion construction works. Since \(3\mid s\), every output is allowed.

#### The rank-three multiplicity-three seed over an exceptional \(pq\)

Keep the original counts \(\mu(pq)=6,\mu(pqr)=3\). Assign multiplicity four to new nodes containing the entire seed \(pqr\), and two to the other new nodes.

For a node containing the seed, with \(s=9\cdot2^h\),
\[
b=2s+3,\qquad D_A=s-2,\qquad D_B=2s-4.
\]
Use
\[
(3s)_E,\quad(3s+3)_A,\quad(4s)_E,\quad(4s+3)_B.
\]
Nodes containing \(pq\) but not the whole seed use the two-visit construction (8). This completes the proof. ∎

### 3.3 What this establishes—and what it does not

**PROVED:** none of these seven seed profiles can be eliminated by any finite iteration of transition system (3), with its existing output exclusions and compulsory-stream rules.

It does **not** establish:

- a global sequence satisfying \(W_2\);
- E-suppliers for these constructions;
- compatibility with every additional global constraint;
- infinite extensions of every individual descendant word;
- exhaustive treatment of auxiliary primes interleaved below the original seed factors.

For the larger exhaustive searches, the limit was 250,000 reachable states per attempted lattice. It was reached in the third-adjunction searches from the square and semiprime seeds, and in the second-adjunction exhaustive searches from the rank-three multiplicity-four seeds. These runs are recorded as incomplete, never as empty languages.

## 4. Closedness results with exact quantifiers

### 4.1 PROVED: exceptional semiprimes are sparse

There is a fixed \(P\) such that, for sufficiently large \(z\),
\[
\begin{aligned}
&\#\{p\le z:p\ge P,\ \mu(p^2)>2\}\\
&\quad+\#\{(p,q):P\le p<q,\ p\le z,\ \mu(pq)=6\}
\le (1+o(1))\sqrt z.
\end{aligned}
\tag{10}
\]

The second count places **no upper bound on \(q\)**.

**Proof.** Every exceptional square has its first two visits while \(p\) is unseen; their outputs are \(3,4\). Every six-visit \(pq\) likewise has its first two visits while both primes are unseen, again outputting \(3,4\).

Consequently each value counted in (10) supplies a distinct occurrence of \(4\) before \(A(p)\). Choose a time just after the A-stream has passed all primes at most \(z\). Its \(U\)-counter is \(z+O(1)\), and hence its \(V\)-counter is
\[
(1+o(1))\sqrt z.
\]
All the charged occurrences of \(4\) precede this time. ∎

If an odd semiprime \(m\le X\) is exceptional, its smaller prime factor is at most \(\sqrt X\). Therefore
\[
\boxed{
\#\{m\le X:m=pq,\ p,q\ge P,\ \mu(m)>2\}
=O(X^{1/4}).
}
\tag{11}
\]

Here \(p=q\) is allowed.

Thus almost all such semiprimes are closed in a strong absolute counting sense. This does not prove that the exceptional set is finite.

### 4.2 PROVED: uniform multiplicative separation closes distinct semiprimes

For every \(\varepsilon>0\), there is \(P_\varepsilon\) such that
\[
p<q,\quad p\ge P_\varepsilon,\quad q\ge(1+\varepsilon)p
\quad\Longrightarrow\quad
\mu(pq)=2.
\tag{12}
\]

**Proof.** At \(A(pq)\),
\[
U=pq-2,\qquad V\sim\sqrt{pq}.
\]
Uniformly in the stated range,
\[
p<V+4<q.
\]
Thus \(C(p)+C(q)=3\). Of the surviving two- and six-visit arrays, only the two-visit array contains \(3\). ∎

This combines the separation argument of ANS-010, lines 326–364, with the subsequent elimination of three-visit semiprimes.

In particular, along any unbounded family of exceptional \(p<q\),
\[
q/p\longrightarrow1.
\tag{13}
\]

### 4.3 PROVED: ordinary prime cubes are closed

There is \(P_1\) such that
\[
p\ge P_1,\quad \mu(p^2)=2
\quad\Longrightarrow\quad
\boxed{\mu(p^3)=2.}
\tag{14}
\]

**Proof.** At \(A(p^3)\),
\[
V\sim p^{3/2}.
\]
The prime \(p\) has completed both visits, while its closed square has had exactly its A-visit. Their total count is three.

The scalar classification with two proper divisors, each of lifetime count two, therefore leaves only
\[
6_A,8_B
\quad\text{or}\quad
6_A,8_B,9_E
\]
with the possible placement of B at the final count-two state.

Suppose \(\mu(p^3)=3\). Adjoin a sufficiently large prime \(r\). The variable proper divisors
\[
r,\quad pr,\quad p^2r
\]
are closed: the last assertion is ANS-027A’s ordinary-square adjunction result. The target \(p^3r\) has
\[
b=3+2+2+3-1=9,\qquad k=3.
\]
Its language is empty by Section 2. Contradiction. ∎

The existing square-adjunction theorem also gives the exact nested quantifier
\[
\exists P\ \forall p\ge P:
\quad
\mu(p^2)=2
\Longrightarrow
\exists Q(p)\ \forall\text{ primes }q>Q(p),\
\mu(p^2q)=2.
\tag{15}
\]

I have not extended (14)–(15) to all separated squarefree ranks.

### 4.4 Density of a certified closed set

Let \(\mathcal Q\) contain:

- primes \(p\ge P\);
- \(2p\) for primes \(p\ge P\);
- closed odd semiprimes with both prime factors at least \(P\).

Write
\[
Q(X)=\#(\mathcal Q\cap[1,X]).
\]
Then
\[
\boxed{Q(X)\sim \frac{X\log\log X}{\log X}.}
\tag{16}
\]

Indeed, the standard semiprime asymptotic has this main term; excluding finitely many possible prime factors removes \(O(X/\log X)\) values, and (11) removes only \(O(X^{1/4})\). The fixed-rank counting formula is Landau’s theorem; an accessible reference is [the University of Waterloo analytic number theory notes, Theorem 21](https://uwaterloo.ca/pure-mathematics/sites/default/files/uploads/documents/pmath440notes_0.pdf).

Therefore:

- \(\mathcal Q\) has natural density zero;
- the relative density of closed values among the specified odd semiprimes is one;
- the natural density of the **entire** closed set remains undetermined.

Adding the ordinary cubes does not change (16).

## 5. Other forced states and E-predecessors

### 5.1 What an early exceptional \(pq\) forces locally

Suppose \(p<q\) and \(\mu(pq)=6\). At its first two visits,
\[
C(p)=C(q)=0,\qquad C(pq)=1,2.
\]

For sufficiently large \(p,q\), the closed values \(2p,2q\) are also unseen then.

Before the first visit to \(pq\), a first visit to \(2pq\) would output \(5\), so it cannot occur. Between the first and second visits to \(pq\), its first visit may output
\[
4+1+1=6.
\]
After the second \(pq\)-visit, an as-yet-unvisited \(2pq\) would instead output \(7\), and must wait for another divisor-state change.

Thus the early state restricts \(2pq\), but does not force a visit to it.

If a smaller fixed prime \(r\) has already completed its visits, and \(rp,rq\) are closed, then before \(p,q\) appear they are unseen. A first visit to \(rpq\) has the same formula
\[
2+1+2+C(pq)=5+C(pq).
\]
Again, it is possible between the two early \(pq\)-visits, but is not compulsory.

For an unseen larger \(r\),
\[
\operatorname{out}(pqr)
=2+j+C(pq)+C(pr)+C(qr)
\]
while all three primes remain unseen. The pair-product counters may themselves have E-visits. Neither emitter forces \(pqr\) at this early stage.

For \(3pq\), the formula is
\[
\operatorname{out}(3pq)
=2+j+U+C(p)+C(q)+C(pq)+C(3p)+C(3q).
\tag{17}
\]
The unbounded counter \(U\) prevents reduction to a fixed finite output table.

These are specific reasons the early states do not immediately create an empty language.

### 5.2 PROVED: early exceptional deliveries require increasingly complicated sources

An E-delivery \(y\to x\) requires
\[
F_t(y)=x+1,
\tag{18}
\]
not \(C_t(y)=x+1\).

For either of the first two visits to an exceptional square or six-visit semiprime, its prime factors are unseen. At the predecessor time, for all sufficiently late such events,
\[
x>(U_t+2)^2.
\tag{19}
\]

I prove below a uniform inverse-count bound that implies, for every fixed \(k\),
\[
\max_{\Omega(y)\le k}C_t(y)
=O_k\!\left(
U_t\left(\frac{\log U_t}{\log\log U_t}\right)^{k-1}
\right).
\tag{20}
\]
Since \(\tau(y)\le2^{\Omega(y)}\), equations (18)–(20) already imply that \(\Omega(y)\to\infty\) along these early exceptional deliveries.

A quantitative version is available:
\[
\boxed{\Omega(y)>\sqrt{\log U_t}\quad\text{eventually}.}
\tag{21}
\]

Here and below logarithms are natural.

To justify uniformity in the growing rank in (21), let \(H\) be the inverse function defined in Section 6. For sufficiently large \(U\), set
\[
B_1(U)=U,\qquad
B_k(U)=H(2^kB_{k-1}(U)+4).
\tag{22}
\]
All counters of rank at most \(k\) are bounded by \(B_k(U)\). Since \(H(z)\le Cz\log z\) for large \(z\), putting \(T=\log U\) gives, uniformly for \(k\le\sqrt T\),
\[
\log B_k(U)
\le T+\frac{\log2}{2}k^2+O(k\log T).
\tag{23}
\]
This follows by induction, bootstrapping \(B_i(U)\le U^2\). Hence
\[
\log F_t(y)
\le T+\frac{\log2}{2}k^2+O(k\log T)
<2T
\]
when \(k\le\sqrt T\) and \(U\) is sufficiently large. That contradicts (18)–(19).

In particular, the early E-deliveries cannot eventually come from \(6,8,9,12,3p,4p\), or any other bounded-\(\Omega\) family.

This still leaves sources whose factor-count complexity grows with time.

### 5.3 Later E-visits in the four-visit rank-three rows

For separated \(2pq\), the word
\[
12_A,15_E,16_E,18_B
\]
places the two E-visits after \(B(2q)\) and before \(B(pq)\). For fixed \(p\) and \(q\to\infty\),
\[
U\sim V^2\gg2pq
\]
at those visits.

Consequently an E-supplier \(y\) there cannot be divisible by \(3\): otherwise
\[
F_t(y)\ge C_t(3)=U>2pq+1.
\]
The analogous assertion holds for the separated \(pqr\) four-visit row.

This excludes \(6,9,12,3p\) as suppliers at these states. Sources divisible by \(4\) but not \(3\), and more complicated sources, remain possible.

### 5.4 The time bound does not contradict the early branch

The known estimate
\[
U_N\le \sqrt{N/2}+O(\sqrt N/\log N)
\]
is an **upper** bound on \(U_N\). It is compatible with an early exceptional product satisfying \(x>U_N^2\) and \(x\le N+O(1)\).

No lower bound \(U_N\gg\sqrt x\) at the first occurrence of \(x\) has been established here. Reversing the direction of the known time bound would create a false contradiction.

## 6. Closed outputs: gaps and a stronger cumulative bound

### 6.1 Exact avoidance

A non-emitter \(y\ne3,4\) never outputs a closed value \(m\ge5\). Such an output would be a third arrival in addition to \(A(m),B(m)\).

This statement is exact; it does not require a later cutoff once the closed set has been specified.

### 6.2 Consecutive-run formulation

Let
\[
G_{\mathcal Q}(Z)
=
\max\{|I|: I\subseteq[1,Z]\text{ is an integer interval disjoint from }\mathcal Q\}.
\]

While \(R_x\) is constant, successive visits to \(x\) output consecutive integers. Thus the visits in such a block are bounded by \(G_{\mathcal Q}(Z)\), where \(Z\) bounds the outputs involved. Summing over blocks gives
\[
C_N(x)
\le \bigl(R_x(N)+1\bigr)
G_{\mathcal Q}\bigl(\beta_x+C_N(x)+R_x(N)\bigr).
\tag{24}
\]

For \(6,9\), the controlling counter is \(U\); for \(8\), it is \(V\); for \(12\), it is \(U+V+C(6)\).

There is no constant bound on these run lengths for the certified set. By the Chinese remainder theorem, for every \(L\) one can construct \(L\) consecutive integers each divisible by four prescribed distinct primes. None belongs to the certified families above, even after adjoining ordinary cubes or the closed \(p^2q\) family.

Thus a constant-\(g\) argument is unavailable.

### 6.3 PROVED: cumulative skipping gives a sharper usable inequality

For every \(x\ge5\) and \(N\ge6\),
\[
\boxed{Q(C_N(x))\le R_x(N)+\beta_x.}
\tag{25}
\]

**Proof.** Let the successive outputs of \(x\), through its last visit by time \(N\), be
\[
y_j=\beta_x+j+R_x(t_j).
\]
None belongs to \(\mathcal Q\). Between \(y_j\) and \(y_{j+1}\), precisely
\[
R_x(t_{j+1})-R_x(t_j)
\]
integers are skipped. Also,
\[
Q(y_1-1)\le y_1-1=\beta_x+R_x(t_1).
\]
Summing gives
\[
Q(y_{\mathrm{last}})\le\beta_x+R_x(t_{\mathrm{last}}).
\]
Since \(y_{\mathrm{last}}\ge C_N(x)\), equation (25) follows. The zero-visit case is immediate. ∎

Define
\[
H(s)=\max\{z\ge0:Q(z)\le s\}.
\]
Equation (16) implies
\[
H(s)\sim\frac{s\log s}{\log\log s}.
\tag{26}
\]
Therefore
\[
\boxed{C_N(x)\le H(R_x(N)+\beta_x).}
\tag{27}
\]

Unlike (24), this uses the cumulative density of closed values and needs no estimate for maximal short gaps.

### 6.4 Explicit upper budgets

Put
\[
W=C_N(6),\quad Z=C_N(9),\quad T=C_N(12),
\]
and write \(L(u)=\log u/\log\log u\) asymptotically.

| Source | \(R_x(N)\) | Exact inverse bound |
|---|---|---|
| \(6\) | \(U\) | \(C_N(6)\le H(U+4)\) |
| \(9\) | \(U\) | \(C_N(9)\le H(U+2)\) |
| \(8\) | \(V\) | \(C_N(8)\le H(V+4)\) |
| \(12\) | \(U+V+W\) | \(C_N(12)\le H(U+V+W+4)\) |
| \(16\) | \(V+C_N(8)\) | \(C_N(16)\le H(V+C_N(8)+4)\) |
| \(3p\), \(p\) closed | \(U+C_N(p)\) | \(C_N(3p)\le H(U+4)\) |
| \(4p\), \(p,2p\) closed | \(V+C_N(p)+C_N(2p)\) | \(C_N(4p)\le H(V+8)\) |

Consequently,
\[
\begin{aligned}
C_N(6),C_N(9)&\le(1+o(1))U L(U),\\
C_N(8)&\le(1+o(1))V L(V),\\
C_N(12)&\le(1+o(1))U L(U)^2,\\
C_N(16)&\le(1+o(1))V L(V)^2.
\end{aligned}
\tag{28}
\]

Equation (20) follows by induction on \(\Omega(x)\) from (27), using \(\tau(x)\le2^{\Omega(x)}\). The constants in (25) are uniform in the source, which is what permits the stronger argument (22)–(23).

## 7. Correct lower budgets and their comparison with the upper bounds

### 7.1 Which frontier pays for which output?

The following table records outputs guaranteed **by** the indicated compulsory arrival:

| Source family | By A | By B |
|---|---|---|
| Closed \(2p\) | \(6\) | \(6,8\) |
| Closed distinct \(pq\) | \(6\) | \(6,8\) |
| Ordinary \(p^2\) | \(4\) | \(4,6\) |
| Ordinary \(p^3\) | \(6\) | \(6,8\) |
| Separated \(p^2q\), with \(p^2\) ordinary | \(9\) | \(9,12\) |
| Separated \(2pq\) | \(12\) | \(12,16\) |
| Separated \(pqr\), with fixed \(pq\) closed | \(12\) | \(12,16\) |
| Exceptional six-visit \(pq\) | \(3,4,6,8\) | \(3,4,6,8,9,12\) |

For the four-visit rank-three row, \(16\) is an E-output before B, not the A-output.

Using frontiers \(U_N+2,V_N+4\) can place the final arrival and its successor just beyond \(N\). All the lower bounds below absorb this by a bounded endpoint correction.

### 7.2 PROVED lower bounds for \(6,8,9\)

Let
\[
L_2(X)=\#\{pq\le X:P\le p<q,\ \mu(pq)=2\}.
\]
By (11),
\[
L_2(X)\sim\frac{X\log\log X}{\log X}.
\]

Distinct source values give distinct successor positions. Hence
\[
\boxed{
C_N(6)\ge(1-o(1))\frac{U\log\log U}{\log U},
}
\tag{29}
\]
and
\[
\boxed{
C_N(8)\ge(1-o(1))\frac{V\log\log V}{\log V}.
}
\tag{30}
\]

The closed \(2p\) family supplies additional lower-order contributions.

For \(9\), choose one sufficiently large ordinary prime \(p\); such primes exist by (10). Equation (15) gives
\[
C_N(9)\ge
\#\{q\le (U+2)/p^2:q>Q(p),\ q\text{ prime}\}-O(1),
\]
so
\[
\boxed{C_N(9)\gg U/\log U.}
\tag{31}
\]

### 7.3 What separated rank-three tables actually imply

Let \(\mathcal R\) be the union of the separated \(2pq\) and \(pqr\) families to which the two-row table applies, with definite nested thresholds fixed once and for all. Put
\[
R(X)=\#\{m\le X:m\in\mathcal R\}.
\]
Then
\[
C_N(12)\ge R(U+2)-O(1),\qquad
C_N(16)\ge R(V+4)-O(1).
\tag{32}
\]

Without a quantitative bound on the separation thresholds, I cannot replace \(R(X)\) by the full three-almost-prime asymptotic.

There is nevertheless a nontrivial unconditional consequence of the nested quantifiers:
\[
\boxed{\frac{R(X)}{X/\log X}\longrightarrow\infty.}
\tag{33}
\]

**Proof.** Fix any finite set \(\mathcal P\) of sufficiently large primes. For each \(p\in\mathcal P\), all sufficiently large prime \(q\) give an admissible \(2pq\). Require also \(q>\max\mathcal P\), ensuring distinct representations. The prime number theorem gives
\[
\liminf_{X\to\infty}\frac{R(X)}{X/\log X}
\ge\frac12\sum_{p\in\mathcal P}\frac1p.
\]
The reciprocal sum over primes diverges. Let the finite set grow. ∎

Thus
\[
C_N(12)=\omega(U/\log U),\qquad
C_N(16)=\omega(V/\log V).
\tag{34}
\]
These statements do not supply the stronger explicit rates proposed in the request.

### 7.4 Exact bookkeeping at higher ranks

Suppose, additionally, a squarefree \(k\)-factor family is closed and has the required separated divisor states. Its A- and B-outputs are
\[
v_k=3\cdot2^{k-1},\qquad w_k=2^{k+1}.
\tag{35}
\]

The A-output is counted at the A-frontier, the B-output at the B-frontier.

For the upper bounds, set
\[
P_j=C_N(2^j)\quad(j\ge2),\qquad
S_j=C_N(3\cdot2^j)\quad(j\ge0).
\]
Thus \(P_2=V,S_0=U\). Equation (27) gives
\[
P_j\le H\!\left(4+\sum_{i=2}^{j-1}P_i\right)
\qquad(j\ge3),
\tag{36}
\]
and
\[
S_j\le H\!\left(
4+\sum_{i=2}^{j}P_i+\sum_{i=0}^{j-1}S_i
\right)
\qquad(j\ge1),
\tag{37}
\]
with empty sums omitted.

For each fixed \(j\),
\[
P_j=O_j\bigl(VL(V)^{j-2}\bigr),\qquad
S_j=O_j\bigl(UL(U)^j\bigr).
\tag{38}
\]

Even granting a full Landau-sized closed family at every fixed rank, its proposed A-budget lower bound would be of order
\[
\frac{U(\log\log U)^{k-1}}{(k-1)!\log U}.
\]
The upper bound for \(S_{k-1}\) in (38) is larger for every fixed \(k\). The corresponding B comparison has the same outcome with \(V\).

There is therefore **no contradiction in these fixed-rank budgets**.

Summing over all \(k\) does not repair this:

1. closedness at those ranks has not been established;
2. the estimates are not uniform in \(k\);
3. the nested separation thresholds need not cover almost all squarefree values;
4. even a hypothetical aggregate of order \(U\) A-deliveries is compatible with the available time budget.

## 8. Verification, scope, and remaining obstruction

The computational artifacts are:

| Artifact | Purpose |
|---|---|
| `scalar.py`, `scalar_results.json` | Exact scalar languages |
| `lattice.py`, `lattice_results.json` | Reachable-state and terminal-profile enumeration |
| `iterate.py`, `iteration_results.json` | Successive exhaustive adjunction attempts, including incomplete runs |
| `words.py`, `word_results.json` | Complete small projected word languages |
| `witnesses.py`, `witness_results.json` | Individual extension searches and independent replay |
| `towers.py`, `tower_results.json` | Explicit compatible extension constructions |
| `verify.py` | Fresh verification of stored results and constructions |

The executed verification reported:

- the six scalar languages agree with their stored results;
- the criterion in (7) agrees with enumeration for \(1\le d\le128\);
- all 66,902 stored labeled words have allowed, strictly increasing outputs and exactly one A before one B;
- independent reachable-state enumeration agrees with the corresponding word-length sets;
- 63 tower slices replay correctly;
- all seven tower families were verified through six successive prime adjunctions.

These are computations on specified local relaxations. No actual-sequence prefix was regenerated, and no Lean process was run.

On **2026-12-06 JST**, the prior-work searches were:

- `"A384336" infinitely`;
- `site:arxiv.org "A384336"`;
- `site:github.com/the-omega-institute/trureturing "A384336"`;
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`.

The returned [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the full recurrence assertion as conjectural. The targeted searches did not surface a proof resolving it. This was a limited indexed search, not an exhaustive audit; no priority claim is made.

The verification audit time was **2026-12-06 10:42:45 JST**, read from `TZ=Asia/Tokyo date`.

| Requested objective | Status |
|---|---|
| Eliminate the principal exceptional branches by repeated local adjunction | **Not achieved; arbitrarily deep local extensions are proved for those branches.** |
| Completely enumerate every branch through three additions in every separation order | **Incomplete; exact completed ranges and state-limit failures are recorded.** |
| Prove general separated squarefree closedness | **Unresolved.** The scalar induction obstruction is explicit. |
| Strengthen the proved closed class | **PROVED:** sparse exceptional semiprimes, uniform ratio separation, and ordinary cubes. |
| Bound non-emitter outputs using closed values | **PROVED:** exact inverse-count inequality and improved upper budgets. |
| Identify possible early E-suppliers | **PROVED:** bounded-rank suppliers are excluded, quantitatively by (21). |
| Obtain a contradiction from the \(6,8,9,12,16\) budgets | **Unresolved.** Corrected lower and upper budgets remain compatible. |
| Exclude \(W_2\) | **Unresolved.** |

The remaining issue is global supply: the local languages permit the exceptional histories, while their early E-deliveries require sources of growing factor-count complexity. The results above constrain those suppliers but do not yet bound their aggregate capacity.
