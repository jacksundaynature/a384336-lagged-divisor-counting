> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its Propositions 1–4, the 19 profiles and all word counts were checked by Claude (`ANS-036-claude-referee-of-the-W2-inputs.md`): correct (counts re-enumerated independently). **§8–§10 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

# Executive summary

- **Main target unresolved:** this analysis does not exclude \(W_2\), and does not close the exponent window \(1/(2\rho)\le\theta\le1/3\).
- **PROVED under \(W_2\):** fresh terminal triples satisfy a stronger ordering constraint than the request assumes. At \(A(x)\), every prime divisor has completed both visits, while every rank-two proper divisor has not yet received its B-arrival.
- Consequently, the square-root boundary order types disappear. The complete local target languages reduce to **19 divisor-count profiles**, including exceptional proper divisors.
- **PROVED:** a squarefree fresh triple with \(e\) exceptional pair divisors has
  \[
  D(A(x))=9+4e,\qquad D(B(x))=12+4e.
  \]
- **PROVED:** every such squarefree triple emits a value in \(4\mathbb N\setminus3\mathbb N\) **between \(A(x)\) and \(B(x)\), inclusive**.
- This expenditure is distinct for distinct targets, but its deadline is too late to contradict the available budgets.
- **PROVED for the local automaton:** an ordinary \(p^2q\) admits
  \[
  3_E,6_E,9_E,12_A,15_B,
  \]
  with no output in \(4\mathbb N\setminus3\mathbb N\). Thus even a lifetime charging assertion fails for this shape.
- **PROVED under \(W_2\):** a fresh cube requires \(\mu(p^2)=5\). Hence fresh cubes through time \(N\) number
  \[
  O(M_N^{1/6})=U_N^{\rho/3+o(1)}=o(U_N).
  \]
- **PROVED:** fresh triples whose own history contains \(4\) satisfy the same \(O(M_N^{1/6})\) bound.
- **NUMERICAL:** the 19 profile languages have a total of **33,639 profile-indexed words**. Their counts were checked against an independent subset formula. The tables below give a complete compressed parametrization, including outputs, arrival labels, and divisor-state windows.
- **Exact remaining gap:** no argument forces sufficiently many surviving \(pqr\) or \(p^2q\) targets to spend a bounded V-budgeted output while the clock is still small enough. Nor is there a bound preventing heavy proper-divisor counters from supporting many suppliers.
- The original supplier cannot itself supply a second visit to the same \(x\): its successive outputs strictly increase.

## 1. Scope, definitions, and finite cutoffs

All sequence assertions below are conditional on \(W_2\). Assertions about an automaton are explicitly identified as such.

Write
\[
C_t(n)=\#\{j\le t:a(j)=n\},\qquad
F_t(n)=\sum_{d\mid n}C_t(d),
\]
and
\[
U_t=C_t(3),\qquad V_t=C_t(4),\qquad
S=3\mathbb N_{>0}\cup4\mathbb N_{>0}.
\]
The recurrence is
\[
a(t+1)=F_t(a(t))-1.
\]
For an odd target \(x\), its \(j\)-th visit therefore emits
\[
v_j=2+j+D_j,\qquad
D_j=\sum_{\substack{d\mid x\\1<d<x}}C_{t_j}(d).                 \tag{1}
\]

The inherited inputs used here are:

| Input | Source |
|---|---|
| Sufficiently large primes are closed; each fixed value outside \(S\) has finite multiplicity | ANS-027A, lines 72–84 |
| Square multiplicities \(2,4,5\), and distinct-semiprime multiplicities \(2,6\) | ANS-027A, lines 86–122 and its strengthened classification |
| Exceptional squares and semiprimes consume an early \(4\); their counting bound | ANS-029A, lines 364–395 |
| \(V_t\sim\sqrt{U_t}\) | ANS-010, Theorem 3 |
| \(M_N\le U_N^{2\rho+o(1)}\), where \(\zeta(\rho)=2\) | ANS-033A, lines 67–85 |
| Almost every tick has a fresh rank-three terminal target, with \(P^-(x)>u+2\) | ANS-033A, Proposition 1 |
| The inverse-count inequality for fixed sources | ANS-029A, equation (27), lines 688–701 |

Set
\[
\beta=2\rho<4.
\]

Every sufficiently large rank-three target considered here lies outside \(S\), because all its prime factors exceed \(3\). Its proper-divisor lifetime sum is at most
\[
m:=D(\infty)\le 3\cdot2+3\cdot6=24.
\]
At any fixed \(D\), successive target outputs are consecutive integers. Since \(S\) contains no three consecutive integers, at most two target visits can occur at that \(D\). Thus
\[
\mu(x)\le2(m+1)\le50,\qquad v_j\le3m+4\le76.                \tag{2}
\]

This makes the output exclusion legitimate with one fixed cutoff: wait past the last occurrence of every integer in \([1,76]\setminus S\), and choose prime parameters beyond every value in that prefix. Thereafter every output in these finite languages must belong to \(S\).

This does **not** assert that the entire sequence tail lies in \(S\).

## 2. Freshness eliminates the problematic boundary orders

### Proposition 1 — PROVED under \(W_2\)

Let \(x\) be a sufficiently late fresh rank-three terminal target, emitted at a tick with clock \(u\). At \(A(x)\):

1. every prime divisor of \(x\) has completed its A- and B-arrivals;
2. every rank-two proper divisor has completed its A-arrival but not its B-arrival.

**Proof.** We have
\[
P^-(x)>u+2,\qquad x\le u^{\beta+o(1)}.
\]

For \(x=pqr\), with \(p<q<r\),
\[
\frac{r^2}{x}=\frac r{pq}
=\frac{x}{(pq)^2}
\le u^{\beta-4+o(1)}\longrightarrow0.                     \tag{3}
\]
Thus every prime divisor is \(o(\sqrt x)\), and every pair divisor is \(\omega(\sqrt x)\).

For \(x=p^2q\),
\[
\frac{p^2}{x}=\frac1q\longrightarrow0,\qquad
\frac{q^2}{x}=\frac q{p^2}
=\frac{x}{p^4}
\le u^{\beta-4+o(1)}\longrightarrow0.                     \tag{4}
\]
Again, both prime divisors are below \(\sqrt x\) by a factor tending to infinity, and their complementary rank-two divisors are above it.

For \(x=p^3\), the assertion follows from
\[
p\ll p^{3/2}\ll p^2.
\]

At \(A(x)\), \(U=x-2\), hence \(V\sim\sqrt x\). All proper A-arrivals have already occurred because their values are smaller than \(x\). The B-frontier gives the claimed separation. ∎

In particular, for fresh terminal targets:

- \(pqr\) has \(r<pq\) eventually;
- \(p^2q\) has \(q<p^2\) eventually;
- the cases \(r\asymp pq\) and \(q\asymp p^2\) cannot survive.

There remain several orders among individual prime B-arrivals and rank-two A-arrivals. They affect the names of the clock windows, but not the target language once its three parameters
\[
(m,h,g):=\bigl(D(\infty),D(A(x)),D(B(x))\bigr)              \tag{5}
\]
are specified.

## 3. Complete proper-divisor templates

These templates include arrival labels, not just lifetime multiplicities.

| Proper divisor | Lifetime | Proper count at its visits | Complete output word |
|---|---:|---|---|
| Prime \(p\) | 2 | — | \(3_A,4_B\) |
| Ordinary \(p^2\) | 2 | \(C(p)=(1,2)\) | \(4_A,6_B\) |
| Exceptional \(p^2\) | 4 | \(C(p)=(0,0,1,2)\) | \(3_E,4_E,6_A,8_B\) |
| Exceptional \(p^2\) | 5 | \(C(p)=(0,0,1,2,2)\) | \(3_E,4_E,6_A,8_B,9_E\), or \(3_E,4_E,6_A,8_E,9_B\) |
| Closed \(pq\), \(p\ne q\) | 2 | \(C(p)+C(q)=(3,4)\) | \(6_A,8_B\) |
| Exceptional \(pq\) | 6 | \(C(p)+C(q)=(0,0,1,2,2,4)\) | \(3_E,4_E,6_E,8_A,9_E,12_B\), or \(3_E,4_E,6_E,8_E,9_A,12_B\) |

For example, an exceptional pair has completed five visits before the first B-arrival of either prime. Its sixth visit is its compulsory B-arrival. Therefore, at \(A(x)\), an exceptional pair divisor contributes \(5\), while a closed pair contributes \(1\).

A multiplicity-five square is the only proper divisor here that can still have an E-visit after its B-arrival. This explains the cases \(g=m-1\) below.

For \(p<q<r\), the possible sets of exceptional pairs in this order relaxation are
\[
\varnothing,\quad
\{pq\},\quad
\{qr\},\quad
\{pq,pr\},\quad
\{pq,qr\},\quad
\{pq,pr,qr\}.                                             \tag{6}
\]
In particular, exceptional \(pr\) forces exceptional \(pq\).

Indeed, if \(pq\) were closed, then
\[
B(p)<A(pq)<A(pr).
\]
But an exceptional \(pr\) requires both prime counts to equal one at \(A(pr)\), contradicting the earlier \(B(p)\).

These templates are merged subject to:

- increasing value order in each compulsory stream;
- the displayed proper-count requirements;
- Proposition 1;
- exactly one A- and one B-arrival for every node.

They describe the proper-divisor part of the local automaton. E-suppliers remain external.

## 4. A complete compressed table of target histories

The following is a finite parametrization of **every target word in the stated local automaton**. It records each output and its divisor-state window. It does not assert that the missing E-suppliers exist in the actual sequence.

### 4.1 Universal row-expansion rule

Fix one profile \((m,h,g)\) from the tables below.

Choose integers
\[
2\le a<b\le2(m+1),
\]
where \(a\) and \(b\) are the visit numbers of \(A(x)\) and \(B(x)\). Set
\[
v_A=2+a+h,\qquad v_B=2+b+g.                               \tag{7}
\]

Keep the row only if \(v_A,v_B\in S\). Then:

1. Choose any \(a-2\) element subset
   \[
   P\subset S\cap[4,v_A-1].
   \]
2. Choose any \(b-a-1\) element subset
   \[
   Q\subset S\cap[v_A+1,v_B-1].
   \]
3. Write \(P,Q\) in increasing order and form
   \[
   3_E,\quad P_E,\quad(v_A)_A,\quad Q_E,\quad(v_B)_B.
   \]
4. Append any increasing suffix \(r_1<\cdots<r_k\) in \(S\), all labeled E, satisfying
   \[
   r_i>v_B,\qquad r_i\le v_B+i+(m-g).                     \tag{8}
   \]
   The empty suffix is allowed.

Every selected output \(v_j\) occurs at
\[
\boxed{D_j=v_j-j-2.}                                     \tag{9}
\]

A word of length \(n\) requires exactly
\[
\boxed{n-3\text{ further E-arrivals after the initial fresh arrival}.} \tag{10}
\]

If \(g=m\), the suffix consists of consecutive allowed integers immediately following \(v_B\). If \(g=m-1\), it can skip at most one integer in total.

These rules are the complete compressed table: subset choices are independent, and choices with insufficient subset cardinality contribute no word.

### 4.2 Why this parametrization is exact

**PROVED for the local automaton.**

Successive outputs strictly increase. Conversely, for strictly increasing integer outputs,
\[
D_{j+1}-D_j=v_{j+1}-v_j-1\ge0.
\]
Thus choosing increasing output subsets automatically gives nondecreasing divisor counts.

Equation (7) fixes the compulsory counts at A and B. Before A, monotonicity gives \(0\le D_j\le h\); between A and B, it gives \(h\le D_j\le g\). Equation (8) is exactly the remaining condition \(D_j\le m\) after B.

Every proper-divisor visit increases \(D\) by one. Hence a compatible proper-divisor schedule supplies every intermediate count needed by the word.

For a specified schedule
\[
\sigma_1<\cdots<\sigma_m
\]
of proper-divisor visits, let \(\mathcal W_d\) denote the interval with \(D=d\). An E-output \(v_j\) is placed in
\[
\mathcal W_{v_j-j-2},
\]
on the appropriate side of A and B. This gives the requested clock window for **each** history, under **every** compatible order type.

The automaton abstracts the intervening sequence and E-suppliers. It does not prove that an actual sequence has enough intervening positions to realize each abstract insertion.

### 4.3 Squarefree triples: complete profile table

Let \(e\) be the number of exceptional pair divisors. Proposition 1 and the proper templates give
\[
m=12+4e,\qquad h=9+4e,\qquad g=m.                         \tag{11}
\]

The counts below are **NUMERICAL exhaustive counts**, independently checked by the row-expansion formula.

| Exceptional pairs \(e\) | \(m\) | \(h\) | \(g\) | Target words | Words avoiding \(4\mathbb N\setminus3\mathbb N\) |
|---:|---:|---:|---:|---:|---:|
| 0 | 12 | 9 | 12 | 179 | 0 |
| 1 | 16 | 13 | 16 | 429 | 0 |
| 2 | 20 | 17 | 20 | 7,753 | 0 |
| 3 | 24 | 21 | 24 | 22,935 | 0 |

For the all-closed case, the universal expansion reduces to just six \((a,b)\) rows:

| \(a\) | \(b\) | A-output | B-output | Possible total lengths | Number of words |
|---:|---:|---:|---:|---|---:|
| 4 | 6 | 15 | 20 | 6, 7 | 40 |
| 4 | 7 | 15 | 21 | 7 | 30 |
| 5 | 6 | 16 | 20 | 6, 7 | 40 |
| 5 | 7 | 16 | 21 | 7 | 40 |
| 7 | 10 | 18 | 24 | 10 | 21 |
| 9 | 10 | 20 | 24 | 10 | 8 |
| **Total** | | | | | **179** |

For example, the first row chooses two outputs from
\[
\{4,6,8,9,12\},
\]
one output from \(\{16,18\}\), and optionally appends \(21_E\) after \(20_B\). This gives \(10\cdot2\cdot2=40\) words.

Equation (9) supplies every omitted divisor-state entry.

### 4.4 \(p^2q\): complete profile table

Let
\[
s=\mu(p^2)\in\{2,4,5\},\qquad
t=\mu(pq)\in\{2,6\}.
\]
Then
\[
m=4+s+t.
\]

Both orders \(q<p\) and \(p<q<p^2\) have the same profile table. Their named clock windows differ, but the target only sees \(D\).

| \(s\) | \(t\) | \(m\) | \(h\) | \(g\) | Target words | Avoiding \(4\mathbb N\setminus3\mathbb N\) |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | 2 | 8 | 6 | 8 | 25 | 1 |
| 2 | 6 | 12 | 10 | 12 | 167 | 4 |
| 4 | 2 | 10 | 8 | 10 | 97 | 2 |
| 4 | 6 | 14 | 12 | 14 | 362 | 7 |
| 5 | 2 | 11 | 8 | 10 | 119 | 2 |
| 5 | 2 | 11 | 8 | 11 | 140 | 0 |
| 5 | 2 | 11 | 9 | 11 | 138 | 3 |
| 5 | 6 | 15 | 12 | 14 | 454 | 7 |
| 5 | 6 | 15 | 12 | 15 | 196 | 0 |
| 5 | 6 | 15 | 13 | 15 | 630 | 9 |

Here is a fully expanded family description of the 25 all-closed words.

Let \(P\) range over the six two-element subsets of \(\{4,6,8,9\}\), written increasingly, and put
\[
Q=3_E,4_E,6_E,8_E,9_E,12_E.
\]

| Prefix | Continuation | Number |
|---|---|---:|
| \(3_E,P_E,12_A\) | \(15_B\), or \(15_B,16_E\), or \(15_E,16_B\) | 18 |
| \(Q\) | \(15_A,18_B\) | 1 |
| \(Q,15_A,16_E,18_E\) | \(20_B\), or \(20_B,21_E\), or \(20_E,21_B\) | 3 |
| \(Q,15_E,16_A,18_E\) | Same three continuations | 3 |
| **Total** | | **25** |

The unique V-budget-free word is
\[
\boxed{3_E,6_E,9_E,12_A,15_B.}                            \tag{12}
\]

### 4.5 \(p^3\): complete profile table

| \(\mu(p^2)\) | \(m\) | \(h\) | \(g\) | Target words | Avoiding \(4\mathbb N\setminus3\mathbb N\) |
|---:|---:|---:|---:|---:|---:|
| 2 | 4 | 3 | 4 | 0 | 0 |
| 4 | 6 | 5 | 6 | 0 | 0 |
| 5 | 7 | 5 | 6 | 0 | 0 |
| 5 | 7 | 5 | 7 | 13 | 1 |
| 5 | 7 | 6 | 7 | 2 | 0 |

The 13-word row consists of:

- \(3_E,9_A,12_B\);
- for each three-element subset \(P\subset\{4,6,8,9\}\),
  \[
  3_E,P_E,12_A
  \]
  followed by one of
  \[
  15_B;\qquad15_B,16_E;\qquad15_E,16_B.
  \]

The two-word row consists of
\[
3_E,4_E,6_E,8_E,9_E,12_E,
\]
followed by either
\[
15_A,16_E,18_B
\quad\text{or}\quad
15_E,16_A,18_B.
\]

These are all the fresh-cube words in this automaton.

The three empty rows also follow directly from the subset criterion. For example, with \((m,h,g)=(6,5,6)\), the only feasible A-visit numbers are \(a=2,5\), giving A-outputs \(9,12\). In either case, neither the next E-visit nor the required B-visit can have an allowed output.

## 5. Which outputs are V-budgeted?

Let
\[
\mathcal V=4\mathbb N_{>0}\setminus3\mathbb N_{>0}.
\]

For each fixed \(v\in\mathcal V\),
\[
\boxed{C_N(v)=O_v\!\left(V_NL(V_N)^{\Omega(v)-2}\right),}   \tag{13}
\]
where \(L(z)=\log z/\log\log z\).

**Proof.** The base case is \(v=4\). Every proper divisor of \(v\) either lies outside \(S\), and has a fixed finite lifetime count, or is another element of \(\mathcal V\) of smaller rank. Apply ANS-029A’s inverse-count inequality and induct on rank. For fixed powers of \(L\),
\[
L(VL(V)^k)\sim L(V).
\]
This proves (13). ∎

The justification is recursive descent to \(4\), not the assertion that all recurring proper divisors are powers of two. For instance, \(20\mid40\).

Some relevant budgets are:

| Output | Budget |
|---:|---|
| \(4\) | \(V\) |
| \(8,20,28\) | \(O(VL)\) |
| \(16,40\) | \(O(VL^2)\) |
| \(6,9,15,21\) | \(O(UL)\) |
| \(12,18\) | \(O(UL^2)\) |

In particular,
\[
C_N(20)\le H(V_N+C_N(5)+C_N(10)+4)
          =(1+o(1))V_NL(V_N).                            \tag{14}
\]

Also, \(15\in S\). It cannot be discarded as a fixed forbidden output.

### Proposition 2 — PROVED: every squarefree triple pays during \([A(x),B(x)]\)

Every sufficiently late fresh squarefree triple emits an element of \(\mathcal V\) between its A- and B-arrivals, inclusive.

**Proof.** By (11),
\[
D(B(x))-D(A(x))=3.
\]
Suppose all outputs from visit \(a\) through visit \(b\), inclusive, avoid \(\mathcal V\). Since they belong to \(S\), they are all multiples of three.

Their consecutive differences are therefore at least three. Equation (1) gives
\[
D_{j+1}-D_j\ge2.
\]
Consequently,
\[
3=D_b-D_a\ge2(b-a).                                      \tag{15}
\]

On the other hand, the A- and B-outputs are both divisible by three, so
\[
0\equiv v_b-v_a=(b-a)+3\pmod3.
\]
Thus \(b-a\ge3\), contradicting (15). ∎

This proves the zero entries in the squarefree table without relying on enumeration. It also covers exceptional pair divisors.

It does **not** give an early expenditure.

## 6. Explicit surviving histories and their deadlines

### 6.1 Squarefree triples: the late \(20\) survives

The history in ANS-033A, Proposition 9, is **CORRECT**:

| Visit | Label | \(D\) | Output | Window |
|---:|---|---:|---:|---|
| 1 | E | 0 | 3 | Before every proper-divisor visit |
| 2 | E | 2 | 6 | After \(A(q)\), before \(A(r)\) |
| 3 | E | 4 | 9 | After \(B(p)\), before \(A(pq)\) |
| 4 | A | 9 | 15 | At \(A(pqr)\) |
| 5 | E | 11 | 18 | After two pair B-arrivals, before the third |
| 6 | B | 12 | 20 | At \(B(pqr)\) |

For comparable primes with fixed positive relative separation, these windows respect the clock asymptotics and the closed-pair templates.

This word requires three further E-arrivals after the initial one. Its only V-budgeted output is
\[
20\quad\text{at}\quad V=x-4.
\]

### 6.2 \(p^2q\): no V-budgeted output at all

Take \(p<q\) comparable with fixed relative separation, with \(p^2,pq\) closed. The following proper order is compatible with the clock constraints:
\[
A(p)<A(q)<A(p^2)<B(p)<A(pq)<B(q)
<A(x)<B(p^2)<B(pq)<B(x).
\]

Then (12) has the exact realization:

| Visit | Label | Counts at \(p,q,p^2,pq\) | \(D\) | Output |
|---:|---|---|---:|---:|
| 1 | E | \((0,0,0,0)\) | 0 | 3 |
| 2 | E | \((1,1,0,0)\) | 2 | 6 |
| 3 | E | \((2,1,1,0)\) | 4 | 9 |
| 4 | A | \((2,2,1,1)\) | 6 | 12 |
| 5 | B | \((2,2,2,2)\) | 8 | 15 |

The two further E-arrivals lie respectively in
\[
(A(q),A(p^2)),\qquad(B(p),A(pq)).
\]
Every output is divisible by three. No V-budgeted output is forced even over the entire target lifetime.

This is a counterexample to the proposed **local universal charging statement**, not a counterexample to the original recurrence conjecture.

### 6.3 Cubes: no early second target visit is necessary

The surviving word
\[
3_E,9_A,12_B
\]
has \(D=0,5,7\). It requires no further E-arrival to the cube itself.

Its square divisor has multiplicity five and supplies its own early \(4\). Thus cube sparsity comes from the square divisor, not from forcing an early second visit to the cube.

## 7. Two actual sparsity deductions

### Proposition 3 — PROVED: fresh cubes are sparse

There are constants \(P,C\) such that, for sufficiently large \(Y\),
\[
\#\{p^3\le Y:p\ge P,\ p^3\text{ is fresh at its first visit}\}
\le CY^{1/6}.                                            \tag{16}
\]

**Proof.** The complete cube table shows that freshness requires \(\mu(p^2)=5\). In particular, \(p\) is exceptional.

ANS-029A’s exceptional-square bound gives
\[
\#\{p\le z:\mu(p^2)>2\}=O(\sqrt z).
\]
Put \(z=Y^{1/3}\). ∎

Therefore, through time \(N\),
\[
K_{\mathrm{cube}}(N)
=O(M_N^{1/6})
=U_N^{\beta/6+o(1)}
=U_N^{\rho/3+o(1)}
=o(U_N).                                                 \tag{17}
\]

### Proposition 4 — PROVED: target histories containing \(4\) are sparse

For sufficiently large \(Y\),
\[
\#\{x\le Y:x\text{ is a fresh rank-three target whose own history emits }4\}
=O(Y^{1/6}).                                              \tag{18}
\]

**Proof.** Since the first output is \(3\), an output \(4\) must be the second target output, at \(D=0\).

It therefore occurs before \(A(P^-(x))\). Since \(\Omega(x)=3\),
\[
P^-(x)\le x^{1/3}\le Y^{1/3}.
\]
All charged outputs occur before the A-stream reaches \(Y^{1/3}+O(1)\). At that horizon,
\[
V=O(Y^{1/6}).
\]
Distinct targets supply distinct successor positions. ∎

Thus almost every terminal triple must avoid output \(4\) throughout its own lifetime.

The surviving words in Section 6 show why this does not finish the argument.

### What is not proved for \(p^2q\)

No \(o(U_N)\) bound for all fresh \(p^2q\) targets is established.

Sparse exceptional squares or pairs do not automatically imply sparse targets containing them. A single divisor \(p^2\) can belong to many targets \(p^2q\); its earlier \(4\)-output cannot be charged separately to each target.

Even ordinary \(p^2q\) targets have the V-budget-free history (12).

## 8. The precise failure of the budget comparison

Let
\[
F(Y)=\#\{x\le Y:x\text{ is a sufficiently late fresh rank-three terminal target}\}.
\]

The existing estimates imply
\[
Y^{1/\beta-o(1)}
\le F(Y)
\le Y^{1/3}+O(1).                                        \tag{19}
\]

For the upper bound, \(x>(u+2)^3\) implies that such a target must occur before clock \(Y^{1/3}+O(1)\).

For the lower bound, all but \(o(H)\) ticks through clock \(H\) have rank-three targets, and their values are at most \(H^{\beta+o(1)}\). Invert this bound with an arbitrary fixed exponent slack.

Now compare the relevant deadlines:

| Deadline for targets \(x\le Y\) | Clock size | Fixed V-budgeted output capacity |
|---|---|---|
| A-stream reaches \(Y\) | \(U\asymp Y,\ V\asymp Y^{1/2}\) | \(Y^{1/2+o(1)}\) |
| B-stream reaches \(Y\) | \(V\asymp Y,\ U\asymp Y^2\) | \(Y^{1+o(1)}\) |

Both capacities exceed even the upper bound \(F(Y)\le Y^{1/3}+O(1)\).

Therefore:

- charging every squarefree target by \(B(x)\) does not contradict the budgets;
- even a hypothetical charge for every target by \(A(x)\) would not contradict this value-frontier comparison.

For a dyadic block \(H\le u<2H\), the necessary missing result must give a substantially earlier deadline. For example, if every one of \((1-o(1))H\) targets supplied an output in a fixed finite subset of \(\mathcal V\) while
\[
U\le H^{2-\delta}
\]
for some fixed \(\delta>0\), then
\[
O\!\left(H^{1-\delta/2+o(1)}\right)=o(H)
\]
available occurrences would give a contradiction.

The present forced squarefree expenditure begins only at \(A(x)\), where
\[
U=x>H^3.
\]
That is insufficient.

## 9. The supplier’s next visit does not force a target revisit

Suppose a supplier \(y\) emits the fresh target \(x\) at time \(t\). The exact statement is
\[
F_t(y)=x+1,                                               \tag{20}
\]
not \(C_t(y)=x+1\).

If \(t'>t\) is the next visit to the same supplier, and it emits \(x'\), then
\[
\boxed{x'-x
=1+\sum_{\substack{d\mid y\\d<y}}
       \bigl(C_{t'}(d)-C_t(d)\bigr).}                     \tag{21}
\]

Consequences:

1. \(x'>x\).
2. The same supplier can never supply a second visit to \(x\).
3. The next output need not be another fresh triple.
4. If no proper-divisor counter changes, then \(x'=x+1\); this is even when \(x\) is an odd triple.
5. A next visit to \(y\) need not exist unless additional information forces one.

Thus the original supplier does not provide the missing early second visit.

ANS-033A, Theorem 8, remains useful but insufficient. In \(H\le u<2H\), almost all terminal events can be assigned to
\[
H^{\beta-3+o(1)}
\]
heavy proper divisors, each with count at least \(H^{3-o(1)}\).

What is missing is a bound on reuse. For example, for fixed small \(\varepsilon>0\), a bound of
\[
H^{4-\beta-2\varepsilon}
\]
events per sufficiently heavy divisor would combine with the known number of heavy divisors to give \(o(H)\) total events. Neither (21) nor the local target tables establish such a bound.

Accumulated divisor counts are reusable contributions to supplier sums.

## 10. Would eliminating \(p^2q\) improve the cubic exponent?

Not by distinctness alone.

If only \(pqr\) remained, with \(p<q<r\) and all three primes exceeding \(u+2\), one could write
\[
x\ge(u+3)(u+5)(u+7).
\]
This improves lower-order terms but leaves the exponent three unchanged.

Distinct primes can lie in arbitrarily short fixed relative intervals at sufficiently large scales. Therefore distinctness supplies no fixed exponent improvement \(x\ge u^{3+\delta}\).

An improvement would require an additional spacing or supply theorem.

## 11. Referee audit of the requested inferences

| Location | Verdict | Exact issue and repair |
|---|---|---|
| the request: “\(D(t)\) … is an explicit function of the 3-clock and 4-clock” | **CORRECT for closed proper divisors; GAP otherwise** | Exceptional divisors have E-visits. Use the templates in Section 3. |
| Lines 28–29: proposed exclusion of \(15\) | **WRONG, then corrected in the request** | \(15\in S\), and its available upper budget is U-driven. |
| Lines 31–35: lifetime V-expenditure implies \(\#\text{fresh}\le V L^2\) at the original horizon | **GAP** | A common deadline is missing. Section 8 gives the correct comparisons. |
| Lines 36–38: recurring proper divisors are powers of two | **WRONG literally; budget conclusion repairable** | For example, \(20\mid40\). Induction over proper divisors proves (13). |
| Line 39: \(14+j_B\) for an all-closed squarefree triple | **CORRECT** | But \(j_B=2\) is not a fresh history: a fresh target also has its initial E-arrival. The actual generic fresh possibilities are listed in Section 4.3. |
| Line 40: B occurs at the total lifetime proper count | **CORRECT for squarefree triples; GAP for a multiplicity-five square divisor** | Its last E-visit can occur after \(B(x)\), giving \(g=m-1\). |
| Line 43: targets at ticks \(u\le H\) all lie above \(H^3/8\) | **WRONG as stated** | That lower bound applies to a block such as \(H/2\le u\le H\), not to all earlier ticks. |
| Lines 48–49: a second visit at \(D=0\) outputs \(4\) | **CORRECT** | Proposition 4 supplies a valid future-deadline count for this subclass. |
| Lines 51–52: supplier “counter \(x+1\)” | **GAP in terminology and proposed implication** | It is \(F_t(y)\). Equation (21) shows that the supplier cannot repeat \(x\). |
| Lines 57–58: sparsity of both repeated-prime shapes would leave squarefree triples | **CORRECT conditional implication; premise incomplete** | Cubes are sparse. General \(p^2q\) sparsity remains unproved. |
| ANS-033A, lines 634–673, Proposition 9 | **CORRECT as a local history** | Its \(20\)-output occurs at \(B(x)\), too late for the proposed original-clock charge. |

## 12. Computational verification and reproducibility

The computations used only local automata. No actual-sequence prefix was generated.

Files (not included here):

| File | Purpose |
|---|---|
| `automaton.py` | Proper-divisor templates, stream-order enumeration, target-state recursion, independent subset enumeration |
| `verify.py` | Fresh regeneration, independent count comparisons, word replay, witness checks |
| `fresh_profiles.json` | Proper-divisor profiles after applying Proposition 1 |
| `all_profile_tables.json` | Complete compressed \((a,b)\) tables, including conservative auxiliary profiles |
| `closed_m*_h*.tsv` | Explicit closed-divisor words, divisor counts, further E-arrivals, and V-budgeted outputs |
| `results.json`, `computation.log` | Initial conservative order-enumeration results |

The final command was:
```text
python3 verify.py
```

It reported:

| Verification | Executed range | Result |
|---|---:|---|
| Conservative proper lifetime/order cases | 37 | Passed |
| Conservative scalar profiles | 41 | Passed |
| Independent total and V-free count comparisons | 82 | Passed |
| Individually replayed target words | 1,712 | Passed |
| Explicit principal witnesses | 3 | Passed |
| Fresh lifetime/order cases after Proposition 1 | 23 | Passed |
| Fresh proper states, summed over cases | 3,417 | Passed |
| Fresh scalar profiles | 19 | Passed |
| Sum of fresh profile-language sizes | 33,639 | Passed |

The 33,639 figure is a sum over profiles. It is not a count of actual-sequence events, and not all those words were individually replayed; their counts were independently verified by the subset construction.

The verification timestamp was **2026-12-06 11:27:44 JST**, read from `TZ=Asia/Tokyo date`.

## 13. Prior-work check and final status

At **2026-12-06 11:23:42 JST**, the following indexed searches were made:

- `site:oeis.org/A384336`
- `site:arxiv.org "A384336"`
- `site:github.com/the-omega-institute/trureturing "A384336"`
- `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`

The returned [OEIS entry](https://oeis.org/A384336) still states infinite recurrence of every integer above two as conjectural. The other targeted queries supplied no matching resolution in the returned results. This was a limited indexed check, not an exhaustive literature or pull-request audit; no priority claim is made.

The completed local classification establishes cube sparsity, sparsity of target histories containing \(4\), and a compulsory—but late—V-budgeted output for every squarefree triple. It leaves viable \(p^2q\) languages with no such output.

The unresolved mathematical requirement is an **early expenditure or supplier-reuse bound** strong enough to cover almost all terminal triples. Without it, the window
\[
\boxed{\frac1{2\rho}\le\theta\le\frac13}
\]
remains open.
