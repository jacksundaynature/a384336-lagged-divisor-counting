> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns whether 7 occurs infinitely often in A384336 (status: `notes/15_seven_status.md`). **Not refereed.** Its completed-lifetime pair bound was light-checked in its ANS-063 form (`ANS-048` §7). Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; local file links are replaced by bare file names; remarks about the computing environment are removed; the mathematics is unchanged.

UNRESOLVED beyond 6

**Executive summary**

- The accepted recurrence range remains \(3\le m\le6\). I do not prove recurrence of \(7\).
- **PROVED:** under \(F_m\), the emitter set satisfies
  \[
  E_0(m):=\{4\}\cup\{p<m:p\text{ odd prime}\}\subseteq E,
  \qquad \pi(m-1)\le |E|\le m-3.
  \]
  Additional emitters may be composite. A sufficiently large prime has between \(|E|\) and \(m-3\) visits, not necessarily exactly \(|E|\).
- **PROVED:** the ordered-clock inequalities hold with complete endpoint handling. For any finite collection of odd-prime streams together with \(4\), the explicit unconditional bound is
  \[
  C_N(k+2)\ge \pi(c_k(N))-2.
  \]
- **PROVED unconditionally:** a useful replacement for an unjustified nonsaturated crossing estimate is
  \[
  \pi(F_N(x)-1)\le P_N(x)+C_N(3)+3.
  \]
- **PROVED under \(F_7\), in both emitter cases:** if \(B_N\) counts sufficiently large primes whose **entire lifetime of visits** has finished by \(N-1\), then
  \[
  \binom{B_N}{2}\le
  C_N(3)+C_N(4)+C_N(5)+C_N(6)+C_N(8)+C_N(9)+C_N(10),
  \]
  and hence \(B_N=O(\sqrt{U_N}\log U_N)\).
- With four emitters, this gives the desired slow-clock bound
  \[
  \min_{e\in E}C_N(e)=O(\sqrt{U_N}(\log U_N)^2).
  \]
  With three emitters, compulsory completion need not be lifetime completion.
- **PROVED about the local relaxation:** even when every large prime has exactly three visits, \(F_7\) permits compatible \(q,2q,pq,q^2\) histories in which the first \(2q\) outputs \(6\), not \(5\). An analogous history works for every possible fourth emitter.
- **NUMERICAL:** all four projected history families were enumerated for the no-additional-emitter case for \(7\le m\le30\): 3,755 parameter rows. Every row is nonempty. Joint stream-order searches also retain a history without an early \(2q\) for every such \(m\).
- **NUMERICAL:** the fourth-emitter case of \(F_7\) reduces, for these tables, to nine exhaustive classes; all retain histories.
- **NUMERICAL:** independent generation through position \(1{,}000{,}001\) passed 9,999,940 ordered-clock inequality checks.
- The missing induction step is therefore substantive. The computations below are finite local obstructions to the proposed extension, not counterexamples to the OEIS conjecture.

**1. Definitions and the precise induction hypothesis**

Use one-based indexing:
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{j<t:a(j)\mid a(t)\}\quad(t\ge2).
\]
This is the recurrence in [OEIS A384336](https://oeis.org/A384336).

Write
\[
C_N(x)=\#\{t\le N:a(t)=x\},\qquad
F_N(x)=\sum_{d\mid x}C_N(d),
\]
\[
P_N(x)=\sum_{\substack{d\mid x\\d<x}}C_N(d),\qquad
\mu(x)=\lim_{N\to\infty}C_N(x).
\]
Thus
\[
a(t+1)=F_t(a(t))-1. \tag{1}
\]

The accepted inputs are the frozen counts
\[
C_N(1)=3,\qquad C_N(2)=2\qquad(N\ge5),
\]
and recurrence of \(3,4,5,6\), with \(6\) supplied by ANS-049. No Lean verification was performed here.

For an induction step at \(m\ge7\), the hypotheses would be
\[
I_m:\quad \mu(v)=\infty\quad(3\le v<m),
\qquad
F_m:\quad \mu(m)<\infty. \tag{2}
\]
Let
\[
R=\{v\ge3:\mu(v)=\infty\},
\]
and let \(E\) consist of the elements of \(R\) having no proper divisor in \(R\).

Throughout, an asymptotic statement under \(F_m\) means that there are constants and a horizon threshold, depending on the hypothetical world but not on \(N\), for which the statement holds at every later horizon.

**Proposition 1 — Emitter structure. [PROVED]**

Under \(I_m\) and \(F_m\), put \(r=m-3\). Then:

1. \(E\) is finite and
   \[
   E_0(m):=\{4\}\cup\{p<m:p\text{ odd prime}\}\subseteq E,
   \qquad |E_0(m)|=\pi(m-1),
   \]
   \[
   \pi(m-1)\le |E|\le r. \tag{3}
   \]
2. Every additional emitter \(e\in E\setminus E_0(m)\) satisfies \(e>m\) and has no divisor \(d\) with \(3\le d<m\).
3. Every recurring value is divisible by an emitter:
   \[
   R\subseteq S_E:=\bigcup_{e\in E}e\mathbb N. \tag{4}
   \]
4. There is \(P\) such that every prime \(p\ge P\) satisfies
   \[
   |E|\le\mu(p)\le r. \tag{5}
   \]
   Exactly \(|E|\) of its arrivals are compulsory emitter deliveries. Equality \(\mu(p)=|E|\) follows if \(|E|=r\), but does not follow merely from (3).

*Proof.* At successive visits to a fixed source, its outputs strictly increase. For an emitter, all proper-divisor counts eventually stabilize. Its subsequent outputs therefore form a consecutive, unbounded sequence. Each emitter delivers every sufficiently large integer once.

At its \(j\)-th visit, an odd prime outputs \(j+2\). Thus every prime with at least \(m-2\) visits supplies an occurrence of \(m\). Since \(\mu(m)<\infty\), only finitely many primes can have that many visits. This proves the upper bound in (5).

If there were \(r+1\) emitters, their compulsory deliveries would contradict that upper bound. Hence \(E\) is finite.

The odd primes below \(m\), and \(4\), recur by \(I_m\) and have no recurring proper divisor. Every other composite \(v<m\) has a proper divisor \(d\ge3\), which recurs by \(I_m\); therefore it is not an emitter. Since \(m\) itself is not recurring, any additional emitter exceeds \(m\). Its divisibility restriction follows from the same argument.

Finally, every recurring integer has a divisor minimal among its recurring divisors. This divisor is an emitter, proving (4). The compulsory deliveries give the lower bound in (5). ∎

For the first four proposed steps, the possibilities are:

| \(m\) | Required emitters \(E_0(m)\) | Prime cap \(r\) | Number of additional emitters allowed |
|---:|---|---:|---:|
| 7 | \(3,4,5\) | 4 | 0 or 1 |
| 8 | \(3,4,5,7\) | 5 | 0 or 1 |
| 9 | \(3,4,5,7\) | 6 | 0, 1, or 2 |
| 10 | \(3,4,5,7\) | 7 | 0, 1, 2, or 3 |

In particular, under \(F_7\) an additional emitter could, on these structural grounds, be \(11,13,14,17,\ldots\). It need not be prime: \(14\), for example, has the possibly nonrecurring proper divisor \(7\).

The inclusion (4) does **not** assert that the whole sequence eventually lies in \(S_E\). In the local arguments below, only finitely many outside-\(S_E\) outputs are forbidden at a time.

**2. Ordered clocks and a crossing estimate valid without saturation**

Put
\[
U_N=C_N(3),\qquad V_N=C_N(4),\qquad Z_N=C_N(5).
\]

**Proposition 2 — Ordered-clock inequalities. [PROVED]**

Let \(E\) be any finite emitter set, and sort its counts as
\[
c_1(N)\ge\cdots\ge c_h(N),\qquad h=|E|.
\]
There are fixed \(P,N_0\) such that
\[
C_N(k+2)\ge \pi(c_k(N))-\pi(P-1)
\quad(N\ge N_0,\ 1\le k\le h). \tag{6}
\]

There is also an explicit unconditional version. Let \(A\) be any finite set of distinct odd primes, possibly together with \(4\), and sort the counts of its members in the same way. Then
\[
\boxed{C_N(k+2)\ge\pi(c_k(N))-2}
\quad(N\ge7,\ 1\le k\le |A|). \tag{7}
\]
No recurrence assumption on the primes in \(A\) is needed for (7).

*Proof.* After its proper-divisor counts stabilize, an emitter \(e\), at inclusive own count \(j\), outputs
\[
j+b_e,\qquad
b_e=\sum_{\substack{d\mid e\\d<e}}\mu(d)-1\ge2.
\]
Choose \(P\) beyond all stream startup thresholds and \(N_0\) beyond all stabilization times.

A count changes by at most two between \(N-2\) and \(N\). Consequently, the output frontier of \(e\) at horizon \(N-2\) is at least \(C_N(e)\). Every prime
\[
P\le p\le c_k(N)
\]
therefore has at least \(k\) distinct emitter arrivals by \(N-1\). Its \(k\)-th visit outputs \(k+2\) by \(N\). Different primes give different successor positions, proving (6).

For an odd-prime source the output formula is \(j+2\) at every visit; for source \(4\), it is \(j+4\). Each such stream supplies every prime \(p\ge5\) up to the indicated frontier. Only \(2,3\) need be excluded, giving (7). ∎

In particular, for finite \(E\) containing \(3\),
\[
D_N:=\max_{e\in E}C_N(e)
=O(U_N\log(U_N+2)). \tag{8}
\]
This follows from (6) with \(k=1\) and elementary prime-counting inversion.

**Proposition 3 — Unconditional prime crossing. [PROVED]**

For every \(x\ge3\) and \(N\ge5\),
\[
\boxed{\pi(F_N(x)-1)\le P_N(x)+U_N+3.} \tag{9}
\]
Consequently, for an absolute constant \(K\),
\[
C_N(x)\le
K\bigl(P_N(x)+U_N+4\bigr)
\log\bigl(P_N(x)+U_N+5\bigr). \tag{10}
\]

*Proof.* List the occurrences of divisors of \(x\) through \(N\). Their pre-event counter values are exactly
\[
0,1,\ldots,F_N(x)-1.
\]
At an own event \(a(t)=x\), the pre-event value is the output \(a(t+1)\). All other events are proper-divisor events, of which there are \(P_N(x)\).

A fixed source has distinct outputs. Thus its prime outputs through source horizon \(N\) comprise distinct primes visited by \(N+1\). Every distinct odd prime visited by then has a first successor equal to \(3\), by \(N+2\). There are at most
\[
C_{N+2}(3)\le U_N+2
\]
such primes. Allowing one more for \(2\), and charging the remaining crossed prime levels to proper-divisor events, proves (9).

The elementary estimate
\[
\pi(y)\gg y/\log y
\]
implies the inverse bound
\[
\pi(y)\le A\Longrightarrow y=O((A+1)\log(A+2)).
\]
Apply it to \(y=F_N(x)-1\). ∎

The prime estimate used here can be obtained from
\[
4^n/(2n+1)\le {2n\choose n}\le(2n)^{\pi(2n)};
\]
each prime-power contribution to the binomial coefficient is at most \(2n\).

The \(U_N\) term in (9) matters. Without saturation, one cannot simply replace it by a world-dependent constant.

For the particular small values needed below, (7) and (10) give
\[
V_N,Z_N=O(U_N\log U_N),
\]
\[
C_N(6),C_N(9)=O(U_N\log U_N),
\]
\[
C_N(8),C_N(10)=O(U_N(\log U_N)^2). \tag{11}
\]
Indeed, their proper-divisor counts are respectively
\[
5+U_N,\quad 3+U_N,\quad 5+V_N,\quad 5+Z_N.
\]
All bounds in (11) are unconditional.

**3. What the semiprime argument proves throughout \(F_7\)**

**Theorem 4 — Completed-prime bound under \(F_7\). [PROVED]**

Assume \(F_7\). There are \(P,K,N_0\) such that, on defining
\[
B_N=\#\{p\ge P:p\text{ prime and its last visit occurs by }N-1\},
\]
one has
\[
\boxed{
\binom{B_N}{2}
\le
U_N+V_N+Z_N+C_N(6)+C_N(8)+C_N(9)+C_N(10)
} \tag{12}
\]
and
\[
B_N\le K\sqrt{U_N}\log U_N
\qquad(N\ge N_0). \tag{13}
\]

If \(E\) has four members, then additionally
\[
\boxed{
\min_{e\in E}C_N(e)
=O(\sqrt{U_N}(\log U_N)^2).
} \tag{14}
\]

*Proof.* There are two emitter cases.

If \(E=\{3,4,5\}\), sufficiently large primes have three or four visits. The value \(11\) is outside \(S_E\), hence occurs finitely often.

If \(E=\{3,4,5,e\}\), sufficiently large primes have exactly four visits. Here \(e\ge11\), and \(e\) cannot divide both \(11\) and \(13\). Thus at least one of \(11,13\) is outside \(S_E\) and occurs finitely often.

Choose a time \(T\) after the last \(7\) and after all occurrences of whichever of \(11,13\) are finite. Enlarge \(P\) beyond the prime-cap threshold, all emitter values, and every value appearing through \(T\).

Take distinct primes \(p,q\ge P\). I claim that the first visit to \(pq\) precedes the completion of both prime lifetimes.

Otherwise, all proper divisors of \(pq\) have finished before its first visit. Its subsequent outputs are consecutive.

- With three emitters, \(\mu(p)+\mu(q)\in\{6,7,8\}\). The first three outputs are respectively
  \[
  (9,10,11),\quad(10,11,12),\quad(11,12,13).
  \]
  Every row contains forbidden \(11\).
- With four emitters, the first four outputs are
  \[
  11,12,13,14,
  \]
  containing a forbidden member of \(\{11,13\}\).

All these compulsory visits must exist, and they occur after \(T\), a contradiction.

At the first visit to \(pq\), therefore,
\[
C(p)+C(q)\le7.
\]
Its first output is
\[
3+C(p)+C(q)\in\{3,4,5,6,8,9,10\}, \tag{15}
\]
where \(7\) is excluded by the choice of \(T\).

For any two primes counted by \(B_N\), this first product visit occurs before their joint completion, hence its successor is counted by \(N\). Unique factorization makes the product sources distinct, and their successor positions are distinct. This proves (12).

Equation (11) bounds the right side by \(O(U_N(\log U_N)^2)\), proving (13).

Finally, suppose there are four emitters and put
\[
L_N=\min_{e\in E}C_N(e).
\]
All sufficiently large primes up to \(L_N\) have received their four compulsory arrivals by \(N-1\), by Proposition 2. These are their entire lifetimes. Therefore
\[
B_N\ge\pi(L_N)-O(1).
\]
Combining this with (13) and prime inversion proves (14). ∎

There is a useful distinction here:

- With four emitters, the smallest emitter frontier guarantees **lifetime completion**.
- With three emitters, it guarantees only the three compulsory arrivals.

For three emitters, (13) still bounds the number of total-multiplicity-three primes below the common frontier. It does not control when the remaining primes receive their fourth visits.

**4. Why the \(6\)-proof does not close \(F_7\)**

The following are explicit counterexamples to proposed **local inferences**. They are not trajectories of the full sequence, and do not disprove recurrence of \(7\).

**4.1 Three emitters: the fast-\(5\) conclusion fails even without extra prime visits. [PROVED about the local model]**

Assume the allowed local case
\[
E=\{3,4,5\},\qquad \mu(p)=\mu(q)=3,
\]
with \(2<p<q\), and with all visits to the fixed \(p\) completed before the displayed events.

These histories are compatible:

| Source | Counts of \(q\) at its visits | Outputs |
|---|---|---|
| \(q\) | — | \(3,4,5\) |
| \(2q\) | \(1,2,3\) | \(6,8,10\) |
| \(pq\) | \(0,1,2,3\) | \(6,8,10,12\) |
| \(q^2\) | \(1,2,3\) | \(4,6,8\) |

For \(pq\), the formula is
\[
5+j+C(q);
\]
for \(2q\), it is \(4+j+C(q)\); for \(q^2\), it is \(2+j+C(q)\).

Let the emitter labels be \(A,B,C\). A compatible event order is:

1. One additional visit to \(pq\).
2. For each label \(i=A,B,C\), in that order,
   \[
   q_i,\quad(2q)_i,\quad(pq)_i,\quad(q^2)_i.
   \]

Every emitter respects
\[
q<2q<pq<q^2.
\]
All outputs lie in \(3\mathbb N\cup4\mathbb N\cup5\mathbb N\), and none equals \(7\).

In particular, the first \(2q\) follows the first \(q\), and outputs \(6\). Thus the local implication
\[
F_7\Longrightarrow
\text{“first }2q\text{ precedes first }q\text{ and outputs }5”
\]
is not established by these rules, even after additionally imposing three visits per prime.

The precise lost step is ANS-049, line 283:
> “At the first visit, counts \(0,1\) output forbidden \(6,7\).”

Under \(F_7\), count \(0\) instead gives the allowed output \(6\). Likewise, line 318 can no longer exclude a first \(2q\) at \(C(q)=1\).

**4.2 Three emitters with fourth prime visits: compulsory completion is insufficient. [PROVED about the local model]**

Consider the event order
\[
p_A,q_A,p_B,q_B,p_C,q_C,
\quad(pq)_A,(pq)_B,
\quad p_*,
\quad(pq)_C,
\quad q_*,
\]
where stars denote additional prime arrivals.

Both primes have total multiplicity four. The three product outputs are
\[
9,\quad10,\quad12.
\]
They avoid all forbidden outputs of the local \(F_7,E=\{3,4,5\}\) model.

Nevertheless, the first product visit follows all compulsory deliveries to both primes. Thus a common emitter frontier does not justify substituting
\[
B_N\ge\pi(\min(U_N,V_N,Z_N))-O(1)
\]
into (12).

The missing fact would be a bound on the delay of the additional fourth arrivals. No such bound was obtained.

**4.3 Four emitters: a universal surviving history. [PROVED about the local model]**

Let
\[
E=\{3,4,5,e\}
\]
for any structurally admissible fourth emitter. Large primes have exactly four visits.

With a completed fixed prime \(p\), the following histories work for every such \(e\):

| Source | Counts of \(q\) at its visits | Outputs |
|---|---|---|
| \(q\) | — | \(3,4,5,6\) |
| \(2q\) | \(1,2,3,4\) | \(6,8,10,12\) |
| \(pq\) | \(1,1,1,2,4,4\) | \(8,9,10,12,15,16\) |
| \(q^2\) | \(1,2,4,4\) | \(4,6,9,10\) |

A simultaneous event order is
\[
\begin{aligned}
&q_A,(2q)_A,(pq)_A,(pq)_*,(pq)_*,(q^2)_A,\\
&q_B,(2q)_B,(pq)_B,(q^2)_B,\\
&q_C,(2q)_C,q_D,(2q)_D,(pq)_C,(q^2)_C,(pq)_D,(q^2)_D.
\end{aligned}
\]
Again every label respects \(q<2q<pq<q^2\).

All displayed outputs already belong to \(S_{\{3,4,5\}}\). Hence this witness works independently of the identity of \(e\).

The slow-clock bound (14) survives, but the required fast-clock bound does not follow. In particular, the fourth ordered clock feeds occurrences of \(6\):
\[
C_N(6)\ge\pi(c_4(N))-O(1),
\]
not occurrences of the unknown emitter \(e\ge11\).

For example, the formal growth assignment
\[
C(3)=X,\quad C(4)=C(5)=X^{1/3},\quad C(e)=X^{1/4},\quad C(6)=X
\]
is compatible with these clock inequalities and the slow-clock upper bound. This is only an illustration of compatibility of the estimates, not a sequence construction.

**5. Finite enumeration: rules, exhaustive \(F_7\) cases, and the range through \(30\)**

**5.1 The finite model**

Fix a proposed finite emitter set \(E\), put \(h=|E|\), and allow outputs only in
\[
S_E\setminus\{m\}.
\]
For the families considered, a projected profile is a nondecreasing integer sequence
\[
0\le s_1\le\cdots\le s_\ell\le R,
\qquad y_j=b+j+s_j. \tag{16}
\]

The parameters are:

| Family | \(b\) | State \(s_j\) | Bound \(R\) | Requirement for the \(k\)-th selected compulsory visit |
|---|---:|---|---:|---|
| \(q^2\) | 2 | \(C(q)\) | \(\mu(q)\) | \(s_j\ge k\) |
| \(2q\) | 4 | \(C(q)\) | \(\mu(q)\) | \(s_j\ge k\) |
| \(pq\) | 2 | \(C(p)+C(q)\) | \(\mu(p)+\mu(q)\) | \(s_j\ge2k\) |
| \(pq\), fixed completed \(p\) | \(2+\mu(p)\) | \(C(q)\) | \(\mu(q)\) | \(s_j\ge k\) |

Each profile must accommodate \(h\) distinct compulsory visits. Additional own visits are allowed.

Crucially, in a nonsaturated case the final state need **not** be \(R\): additional prime visits can follow the last product visit. The enumerator does not impose that false terminal condition.

The single-family matching test is implemented greedily. If \(k\) compulsory labels have already been assigned, the next own visit can receive another when
\[
s_j\ge k+1
\quad\text{or}\quad
s_j\ge2(k+1),
\]
as appropriate. Assigning an available label earlier cannot reduce the number that can ultimately be assigned.

These are projected histories. They retain the divisor counters and compulsory-arrival constraints, but not all equations of the global sequence.

**Why the enumeration is finite. [PROVED]** Starting at counter level \(b+1\), at most \(R\) proper-divisor events are available. Let \(B\) be the \((R+1)\)-st forbidden level above \(b\). A history reaching beyond \(B\) would have to cross all these forbidden levels using proper-divisor events, which is impossible.

For each fixed world and parameter row, only the finitely many forbidden outputs through \(B\) are needed. Choose a cutoff after their last occurrences, and then choose the parameter primes so large that all relevant source visits follow that cutoff. This justifies the finite model without claiming that the entire tail lies in \(S_E\).

**5.2 Three-emitter \(F_7\) tables — numerical**

The exhaustive projected counts are:

| Family | Lifetime parameter(s) | Profiles | Profiles with \(s_1=0\) |
|---|---|---:|---:|
| \(q^2\) | \(\mu(q)=3\) | 25 | 14 |
| \(q^2\) | \(\mu(q)=4\) | 64 | 33 |
| \(2q\) | \(\mu(q)=3\) | 7 | 3 |
| \(2q\) | \(\mu(q)=4\) | 16 | 8 |
| \(pq\) | \(\mu(p)+\mu(q)=6\) | 78 | 50 |
| \(pq\) | \(\mu(p)+\mu(q)=7\) | 261 | 171 |
| \(pq\) | \(\mu(p)+\mu(q)=8\) | 644 | 420 |
| Completed \(p\), \(pq\) | \((\mu(p),\mu(q))=(3,3)\) | 3 | 2 |
| Completed \(p\), \(pq\) | \((3,4)\) | 8 | 4 |
| Completed \(p\), \(pq\) | \((4,3)\) | 2 | 0 |
| Completed \(p\), \(pq\) | \((4,4)\) | 4 | 0 |

Here \(s_1=0\) means no visits to the variable prime or primes before the first source visit; in a completed-\(p\) row, \(p\) has already finished.

**5.3 All possible fourth emitters reduce to nine table classes**

For the four-emitter case, the lifetime prime counts are exactly four.

The first nine forbidden levels above \(2\) for the core set \(\{3,4,5\}\), with \(7\) forbidden, are
\[
7,11,13,14,17,19,22,23,26. \tag{17}
\]
For \(pq\), there are only eight variable proper-divisor events. If \(e\ge29\), none of the levels in (17) becomes allowed, so no output reaches \(26\). The other three families have smaller relevant bounds.

Consequently all admissible \(e\ge29\) have identical tables. The admissible smaller possibilities are exactly
\[
11,13,14,17,19,22,23,26.
\]
This is an exhaustive reduction for these four table families, not merely a bounded search over \(e\).

The resulting counts are:

| Fourth emitter \(e\) | \(q^2\) | \(2q\) | \(pq\) | \(pq\), completed \(p\) |
|---|---:|---:|---:|---:|
| 11 | 78 | 16 | 1,397 | 5 |
| 13 | 54 | 23 | 983 | 9 |
| 14 | 43 | 21 | 949 | 12 |
| 17 | 22 | 6 | 1,005 | 3 |
| 19 | 20 | 4 | 815 | 1 |
| 22 | 20 | 4 | 376 | 1 |
| 23 | 20 | 4 | 312 | 1 |
| 26 | 20 | 4 | 273 | 1 |
| Any admissible \(e\ge29\) | 20 | 4 | 270 | 1 |

All 36 rows were independently enumerated by dynamic programming and recursive profile generation, with identical counts.

**5.4 Range \(7\le m\le30\) — numerical**

For each \(m\), I enumerated the possible case
\[
E=E_0(m),
\]
including every allowed prime lifetime count
\[
h\le\mu(p),\mu(q)\le r,\qquad h=\pi(m-1),\quad r=m-3.
\]

If \(g=r-h+1\), the four families contribute
\[
g+g+(2g-1)+g^2=g^2+4g-1
\]
parameter rows.

| \(m\) | \(h\) | Free prime slots \(r-h\) | Parameter rows | Empty rows |
|---:|---:|---:|---:|---:|
| 7 | 3 | 1 | 11 | 0 |
| 8 | 4 | 1 | 11 | 0 |
| 9 | 4 | 2 | 20 | 0 |
| 10 | 4 | 3 | 31 | 0 |
| 11 | 4 | 4 | 44 | 0 |
| 12 | 5 | 4 | 44 | 0 |
| 13 | 5 | 5 | 59 | 0 |
| 14 | 6 | 5 | 59 | 0 |
| 15 | 6 | 6 | 76 | 0 |
| 16 | 6 | 7 | 95 | 0 |
| 17 | 6 | 8 | 116 | 0 |
| 18 | 7 | 8 | 116 | 0 |
| 19 | 7 | 9 | 139 | 0 |
| 20 | 8 | 9 | 139 | 0 |
| 21 | 8 | 10 | 164 | 0 |
| 22 | 8 | 11 | 191 | 0 |
| 23 | 8 | 12 | 220 | 0 |
| 24 | 9 | 12 | 220 | 0 |
| 25 | 9 | 13 | 251 | 0 |
| 26 | 9 | 14 | 284 | 0 |
| 27 | 9 | 15 | 319 | 0 |
| 28 | 9 | 16 | 356 | 0 |
| 29 | 9 | 17 | 395 | 0 |
| 30 | 10 | 17 | 395 | 0 |
| **Total** | | | **3,755** | **0** |

For \(m\ge8\), these tables do not enumerate all possible additional-emitter sets. They already exhibit a surviving branch that any induction proof must handle.

I also ran a stronger joint search, retaining emitter labels and the simultaneous constraints
\[
q_i<(2q)_i<(pq)_i
\]
for every label \(i\), with a completed fixed \(p\). It searched the allowed subcase
\[
\mu(p)=\mu(q)=h
\]
for a history with **no \(2q\) before the first \(q\)**.

Results:

- For the \(m=6\) baseline, exhaustive search found no such history.
- For every \(7\le m\le30\), it found and independently validated such a history.
- For all nine fourth-emitter classes of \(F_7\), it also found such a history.

Thus the particular fast-clock mechanism from ANS-049 does not automatically extend to any of the tested new induction steps. This does not establish that another coupled-history argument cannot work.

The \(m=6\) projected baseline also reproduced the earlier counts:
\[
6\quad(q^2),\qquad2\quad(2q),\qquad24\quad(pq).
\]

**6. Two further obstacles to a general induction**

**6.1 The \(3q\) tables require an additional bound**

At the \(j\)-th visit to \(3q\), for \(q>3\),
\[
a(t+1)=2+j+C_t(3)+C_t(q). \tag{18}
\]
Even under \(F_m\), the counter \(C_t(3)\) is unbounded.

Therefore \(3q\) does not have the same finite proper-divisor-event budget as \(q^2,2q,pq\). A finite model can be obtained only after providing an additional restriction, a justified truncation, or an abstraction of this unbounded counter.

I did not obtain such a bound. Treating the four finite tables above as an exhaustive treatment of \(3q\) would be incorrect.

**6.2 Even the simplest completed-pair obstruction eventually disappears**

Suppose one considers the allowed branch
\[
E=E_0(m),\qquad
\mu(p)=h:=\pi(m-1)
\]
for every sufficiently large prime.

If both primes finish before the first \(pq\), its \(h\) compulsory visits can have outputs
\[
2h+3,\ 2h+4,\ldots,3h+2. \tag{19}
\]
The completed-pair contradiction requires at least one of these outputs to be forbidden.

Whenever
\[
3h+2<m,
\]
the entire interval (19) lies among the values already assumed recurring. That particular contradiction is unavailable.

For a concrete example, at \(m=36\),
\[
h=\pi(35)=11,
\]
and (19) is
\[
25,26,\ldots,35.
\]
Every one of these values is required to recur by \(I_{36}\). All eleven product deliveries can occur after both primes complete, respecting each stream’s ordering.

This proves a limitation of the proposed two-prime template even in a branch with no additional prime arrivals. A general induction would need different source families or a stronger global argument.

**7. Line-specific assessment**

| Passage | Verdict | Exact issue or repair |
|---|---|---|
| the request: prime cap, followed by “exactly … the number of emitters” | **CORRECT cap; GAP in equality** | The proved conclusion is \(|E|\le\mu(p)\le m-3\). Equality follows from saturation. |
| the request: an unknown fourth emitter and free slots | **CORRECT** | Additional emitters can also be composite. Section 5.3 handles every fourth-emitter class for the four finite table families. |
| the request: ordered-clock inequalities | **CORRECT** | Proposition 2 gives exact quantifiers and horizon handling. |
| the request: proper-divisor-only logarithmic crossing bounds | **GAP without an additional hypothesis** | Saturation justifies uniformly bounded prime outputs of nonemitters. Without it, Proposition 3 supplies a valid bound with an additional \(U_N\) term. |
| the request: completed primes feeding a slow-clock bound | **CORRECT for lifetime completion; GAP for compulsory completion** | Theorem 4 proves the lifetime-completion version. Section 4.2 shows the missing timing assertion. |
| the request: finite local tables including \(3q\) | **GAP as stated for the same finite-state method** | Equation (18) has an unbounded recurring-divisor counter. A separate reduction is needed. |
| ANS-049, line 283: exclude first \(pq\) states \(0,1\) using forbidden \(6,7\) | **CORRECT under \(F_6\); unavailable under \(F_7\)** | State \(0\) now outputs allowed \(6\), and survives the coupled histories. |
| ANS-049, line 318: exclude first \(2q\) states \(1,2\) | **CORRECT under \(F_6\); unavailable under \(F_7\)** | State \(1\) now outputs allowed \(6\). |
| ANS-049, lines 338–350: obtain a fast \(5\)-clock | **CORRECT under its proved local lemma; GAP in the proposed \(F_7\) extension** | Both emitter cases have explicit local histories lacking the required early \(5\). |
| ANS-047, line 53: unused prime slots obstruct generalization | **CORRECT, but not the only obstruction** | Section 4.1 still blocks the fast-\(5\) extension after artificially removing all extra prime visits. |

No error in the \(F_6\) argument is asserted here.

**8. Real-sequence sanity checks**

**Numerical scope.** An independent C++ program generated the sequence through position \(1{,}000{,}001\). It computed each successor from eligible counts before inserting the current source.

For the first 1,999 recurrence evaluations, it also counted the eligible earlier positions literally and obtained identical values.

The stream set used for the ordered-clock test was
\[
A=\{3,4,5,7,11,13,17,19,23,29\}.
\]
At every \(7\le N\le10^6\), all ten sorted-count inequalities (7) were tested using exact integers. These include bounds stronger than the requested three-stream inequalities.

| Check | Instances |
|---|---:|
| Recurrence evaluations | 999,999 |
| Comparisons with literal eligible-history counting | 1,999 |
| Odd-prime successor formula | 146,920 |
| Ordered-clock inequalities | 9,999,940 |

All passed.

| \(N\) | \(C_N(3)\) | \(C_N(4)\) | \(C_N(5)\) | \(C_N(6)\) | \(C_N(7)\) | \(C_N(8)\) | \(C_N(9)\) | \(C_N(10)\) | Maximum |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 1,000 | 33 | 27 | 26 | 25 | 25 | 23 | 21 | 19 | 247 |
| 10,000 | 147 | 123 | 111 | 111 | 104 | 94 | 96 | 86 | 1,494 |
| 100,000 | 669 | 548 | 498 | 484 | 469 | 449 | 429 | 415 | 9,715 |
| 1,000,000 | 3,455 | 2,805 | 2,546 | 2,419 | 2,327 | 2,217 | 2,126 | 2,067 | 63,231 |

Also,
\[
a(1{,}000{,}001)=8192.
\]

At \(N=10^6\), the ten right-hand sides \(\pi(c_k)-2\) were
\[
480,\ 407,\ 370,\ 342,\ 301,\ 282,\ 264,\ 257,\ 237,\ 220.
\]

These finite observations do not establish recurrence of \(7\) or any larger value.

**9. Reproducibility, search record, and remaining work**

All programs and generated artifacts were written only in the assigned working folder. The answer file was not written manually.

The principal artifacts are:

| Purpose | Program | Results |
|---|---|---|
| Real-sequence audit | `audit.cpp` | `audit_results.txt` |
| Projected tables through \(m=30\) | `local_tables.py` | `local_results.json` |
| Exhaustive fourth-emitter classes | `fourth_tables.py` | `fourth_emitter_results.json` |
| Joint stream-order search | `joint_search.py` | `joint_results.json` |
| Explicit coupled witnesses | `witnesses.py` | `witness_results.json` |

The main enumeration included 95 independent recursive cross-checks; the exhaustive fourth-emitter classification added 36 independently enumerated rows. The joint search performed 34 runs: the \(m=6\) baseline, the 24 core cases \(7\le m\le30\), and nine fourth-emitter classes.

Prior-work searches on **2026-12-06** covered `A384336`, arXiv queries for `A384336` and “lagged divisor,” indexed searches of `the-omega-institute/trureturing`, and Left to Solve pull-request searches. I consulted the [OEIS entry](https://oeis.org/A384336), the [Left to Solve problem page](https://lefttosolve.com/p/oeis-a384336), [reduction PR #154358](https://github.com/lefttosolve2/open-math-agents/pull/154358), and the [trureturing repository page](https://github.com/the-omega-institute/trureturing). The targeted arXiv and trureturing searches returned no relevant sequence-specific proof. This was a limited search, not an exhaustive novelty determination.


The unresolved mathematical requirements are precise:

1. In the three-emitter \(F_7\) branch, control the additional prime-arrival delays, or replace lifetime-completion counting.
2. In both \(F_7\) branches, obtain a fast-clock statement that survives the explicit histories in Section 4.
3. For a general induction, handle every admissible additional-emitter set and the unbounded recurring-divisor counters.
4. Replace the completed-\(pq\) obstruction when its entire compulsory output interval lies below \(m\).

None of these missing statements is supplied by the finite computations above. The full recurrence conjecture, and the first new step \(m=7\), remain unresolved in this answer.