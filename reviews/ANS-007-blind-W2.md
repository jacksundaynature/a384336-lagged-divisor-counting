> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human, under a blind condition: it did
> not read our notes. It studies the hypothetical world W_2 for A384336. All its numbered results were checked by
> Claude (`ANS-009-claude-referee-of-ANS-007-008.md` §8): correct. References to the request are replaced by short
> descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**Not proved:** \(5\) occurs infinitely often. I did not exclude \(W_2\).

**Proved:** \(W_2\) has substantially stronger consequences than those in ANS-005:

\[
\boxed{6,8,9\text{ all occur infinitely often}.}
\]

Moreover, writing \(C_N(x)\) for the number of occurrences of \(x\) through time \(N\), \(W_2\) forces

\[
\boxed{C_N(4)=O\!\left(\sqrt{C_N(3)}\right).}
\]

Thus every sufficiently large prime first occurs after \(3\), and second occurs after \(4\). There are also explicit lifetime-multiplicity classifications:

\[
\begin{aligned}
\mu(2p)&\in\{2,3\},\\
\mu(p^2)&\in\{2,4,5\},\\
\mu(pq)&\in\{2,3,6\}\qquad(p\ne q),
\end{aligned}
\]

for sufficiently large primes. Only \(O(\sqrt{x})\) primes \(p\le x\) can have \(\mu(p^2)\ne2\).

The arguments below are complete mathematical proofs from the granted facts. The numerical checks are reported separately.

**1. Notation, identities, and finite cutoffs**

Write

\[
C_N(x)=\#\{i\le N:a(i)=x\},\qquad
\mu(x)=C_\infty(x),\qquad
S=3\mathbb N\cup4\mathbb N.
\]

Throughout the conditional arguments, assume \(W_2\). The granted consequences give

\[
\mathcal E=\{3,4\},\qquad
\mathcal R\subseteq S,
\]

and every sufficiently large prime has exactly two occurrences, supplied by the two emitters.

The basic identity is

\[
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1.
\tag{1}
\]

After the occurrences of \(1,2\) have finished, the relevant special cases are

\[
\begin{array}{c|c}
a(t)&a(t+1)\\ \hline
3&2+C_t(3)\\
4&4+C_t(4)\\
6&4+C_t(3)+C_t(6)\\
8&4+C_t(4)+C_t(8)\\
9&2+C_t(3)+C_t(9)\\
2p&4+C_t(p)+C_t(2p)\\
p^2&2+C_t(p)+C_t(p^2)\\
pq&2+C_t(p)+C_t(q)+C_t(pq)
\end{array}
\tag{2}
\]

Here \(p,q\) are distinct odd primes where appropriate.

For a sufficiently large integer \(x\), let \(A(x)\) and \(B(x)\) denote its occurrence supplied by \(3\) and \(4\), respectively. Each emitter outputs its large integers in increasing order. In particular,

\[
u<v\quad\Longrightarrow\quad A(u)<A(v),\qquad B(u)<B(v).
\tag{3}
\]

The \(k\)-th visit to \(3\) outputs \(k+2\); the \(k\)-th visit to \(4\) outputs \(k+4\).

A cutoff convention is essential. Under \(W_2\), each fixed value outside \(S\) eventually disappears. This does **not** say that the whole tail lies in \(S\). In each argument below, only a specified finite set of forbidden successors is needed. Choose a time after their last occurrences, then choose primes larger than every value in that finite prefix. All occurrences of the prime products being considered then lie beyond the cutoff.

For the finite classifications below, the forbidden set

\[
\{5,7,10,11,13,14\}
\tag{4}
\]

suffices. When assuming that \(9\) does not recur, add \(9\) to this set.

**2. Exact classifications for small divisor patterns**

**Proposition 1 — CORRECT.** For every sufficiently large prime \(p\),

\[
\mu(2p)\in\{2,3\}.
\]

Its successive outputs are exactly

\[
6,\ 8,\quad\text{and optionally }9.
\tag{5}
\]

Consequently, \(8\) recurs under \(W_2\).

*Proof.* At the \(j\)-th occurrence of \(2p\), let \(c_j\) be the current count of \(p\). Its successor is

\[
4+j+c_j,\qquad 0\le c_j\le2,
\]

and the \(c_j\) are nondecreasing.

At the first occurrence, the possible outputs are \(5,6,7\). Excluding \(5,7\) forces \(c_1=1\), with output \(6\).

There are at least two occurrences of \(2p\), supplied by the emitters. At the second occurrence, \(c_2\ge1\), so excluding output \(7\) forces \(c_2=2\), with output \(8\).

A third occurrence outputs \(9\). A fourth would output \(10\), which is forbidden. Thus (5) follows. Infinitely many distinct values \(2p\) supply distinct occurrences of \(8\). \(\square\)

---

**Proposition 2 — CORRECT.** For every sufficiently large prime \(p\),

\[
\mu(p^2)\in\{2,4,5\}.
\tag{6}
\]

More precisely, the complete possibilities are:

| Lifetime multiplicity | Counts of \(p\) at successive visits to \(p^2\) | Successors |
|---:|---|---|
| \(2\) | \(1,2\) | \(4,6\) |
| \(4\) | \(0,0,1,2\) | \(3,4,6,8\) |
| \(5\) | \(0,0,1,2,2\) | \(3,4,6,8,9\) |

*Proof.* At visit \(j\), the successor is

\[
2+j+c_j,\qquad c_j=C_t(p)\in\{0,1,2\}.
\tag{7}
\]

Both emitter occurrences of \(p^2\) follow an occurrence of \(p\) from the same emitter. Hence at least two entries \(c_j\) are at least \(1\). At the later of the two emitter occurrences of \(p^2\), both occurrences of \(p\) have happened, so some entry equals \(2\).

If there are only two visits, these requirements and exclusion of \(5\) force \((c_1,c_2)=(1,2)\).

If a third visit exists, the second visit cannot have \(c_2=2\), because the third would then output \(7\). The second visit also cannot have \(c_2=1\), because it would output \(5\). Thus \(c_1=c_2=0\). The third visit must have \(c_3=1\), producing \(6\).

The emitter requirements force a fourth visit. Its count must be \(c_4=2\), producing \(8\). A fifth produces \(9\), and a sixth would produce \(10\). This gives exactly the table. \(\square\)

In the four- and five-visit cases, the first two occurrences of \(p^2\), including the resulting occurrence of \(4\), precede the first occurrence of \(p\).

---

The next elementary classification will also be used for prime cubes.

**Lemma 3 — CORRECT.** Suppose successive outputs of a source have the form

\[
2+j+s_j,
\]

where the \(s_j\) are nondecreasing integers in \([0,4]\). Suppose at least two entries satisfy \(s_j\ge2\), and some entry equals \(4\). If the forbidden values in (4) are absent, the complete possible arrays are

\[
\begin{array}{c|l}
\text{Number of visits}&(s_j)\\ \hline
2&(3,4)\\
3&(0,2,4),\ (0,4,4),\ (1,2,4),\ (1,4,4),\ (3,4,4)\\
6&(0,0,1,2,2,4).
\end{array}
\tag{8}
\]

If \(9\) is also forbidden, only \((3,4)\) remains.

*Proof.* Let \(h\) be the first index with \(s_h=4\). It cannot be \(1,4,5\), since these would output \(7,10,11\).

If \(h\ge7\), the first six entries are at most \(3\). The allowed outputs force

\[
s_3\ge1,\qquad s_4\ge2,\qquad s_5\ge2,\qquad s_6\le1,
\]

contradicting monotonicity. Hence \(h\in\{2,3,6\}\).

If \(h=2\), there can be two or three visits, since the fourth would output \(10\). If \(h=3\), there are exactly three. Checking the first two outputs and the requirement of two entries at least \(2\) gives the listed arrays.

If \(h=6\), the preceding entries are forced to be \(0,0,1,2,2\). A seventh visit would output \(13\).

Every three-visit array outputs \(9\) at its third visit. The six-visit array outputs \(9\) at its fifth. This proves the last assertion. \(\square\)

**Corollary 4 — CORRECT.** For sufficiently large distinct primes \(p,q\),

\[
\mu(pq)\in\{2,3,6\}.
\tag{9}
\]

*Proof.* Apply Lemma 3 with

\[
s_j=C_t(p)+C_t(q).
\]

Each emitter occurrence of \(pq\) follows that emitter’s occurrences of both primes, so at least two entries are at least \(2\). At the later emitter occurrence of \(pq\), both primes have completed their two visits, so an entry equals \(4\). \(\square\)

There is a sharper version of ANS-005, equation (24).

**Corollary 5 — CORRECT.** Fix a sufficiently large prime \(p\). For all but finitely many primes \(q\),

\[
\mu(pq)\in\{2,3\},
\]

and its outputs are

\[
6,\ 8,\quad\text{and optionally }9.
\tag{10}
\]

Its first occurrence is between the two occurrences of \(q\); its second occurrence is after the second occurrence of \(q\).

*Proof.* For all but finitely many \(q\), the first occurrence of \(pq\) is after the last occurrence of \(p\). Thus every \(s_j\) in Lemma 3 is at least \(2\). The only remaining arrays are \((3,4)\) and \((3,4,4)\). Subtracting the fixed contribution \(2\) from \(p\) gives the asserted counts of \(q\). \(\square\)

The exceptional finite set still depends on the fixed prime \(p\).

**3. A prime-power obstruction proves that \(9\) recurs**

The following small obstruction supplies a proof independent of the numerical search.

**Lemma 6 — CORRECT.** Let \(s_j\) be nondecreasing integers in \([0,6]\), with outputs \(2+j+s_j\). Suppose the forbidden values in (4), together with \(9\), are absent. It is impossible to have both:

- at least two entries \(s_j\ge4\);
- an entry \(s_j=6\).

*Proof.* For the first six visits, the allowed entries are:

| Visit \(j\) | Allowed \(s_j\) |
|---:|---|
| 1 | \(0,1,3,5\) |
| 2 | \(0,2,4\) |
| 3 | \(1,3\) |
| 4 | \(0,2,6\) |
| 5 | \(1,5\) |
| 6 | \(0,4\) |

Six visits are impossible. Indeed, \(s_3\ge1\), so \(s_4\) is \(2\) or \(6\). To continue to visit five requires \(s_4=2,s_5=5\), after which visit six is impossible.

Thus there are at most five visits. Within these five rows, an entry \(6\) is possible only at visit four. If \(s_4=6\), no fifth visit is possible, and the first three entries are at most \(3\). Hence there is only one entry at least \(4\). \(\square\)

**Theorem 7 — CORRECT.** Under \(W_2\), \(9\) occurs infinitely often.

*Proof.* Suppose instead that \(9\) has finite multiplicity. Choose a sufficiently large prime \(p\) so that every occurrence of

\[
p,\ p^2,\ p^3,\ p^4
\]

is beyond the cutoff for (4) and \(9\).

By Proposition 2,

\[
\mu(p^2)\in\{2,4\};
\]

the five-visit case would output \(9\).

First suppose \(\mu(p^2)=4\). Its count pattern is \(0,0,1,2\). The first two occurrences precede the first occurrence of \(p\), so neither can be supplied by an emitter. Its third and fourth occurrences must therefore be the two emitter occurrences.

At a visit to \(p^3\), put

\[
s=C_t(p)+C_t(p^2)\le6.
\]

Each emitter occurrence of \(p^3\) follows that emitter’s occurrence of \(p^2\). Consequently, at both emitter occurrences of \(p^3\),

\[
s\ge1+3=4.
\]

At the later one, both emitter occurrences of \(p\) and \(p^2\) have happened, so \(s=2+4=6\). This contradicts Lemma 6.

Therefore \(\mu(p^2)=2\).

Now apply Lemma 3 to \(p^3\), using

\[
s=C_t(p)+C_t(p^2)\le4.
\]

The two emitter occurrences provide the required two entries at least \(2\), and an entry \(4\). Since \(9\) is forbidden, the only possibility is

\[
\mu(p^3)=2,\qquad (s_1,s_2)=(3,4).
\tag{11}
\]

Both \(p\) and \(p^2\) now occur exclusively through the two emitters. By their order within each emitter stream,

\[
C_t(p)\ge C_t(p^2)
\]

at every time. Thus at the first occurrence of \(p^3\), equation (11) means

\[
C_t(p)=2,\qquad C_t(p^2)=1,\qquad C_t(p^3)=1.
\tag{12}
\]

Finally consider \(p^4\), with

\[
s=C_t(p)+C_t(p^2)+C_t(p^3)\le6.
\]

Both emitter occurrences of \(p^4\) follow the first occurrence of \(p^3\). Equation (12) therefore gives \(s\ge4\) at both. At the later emitter occurrence, all three proper nontrivial divisors have completed their two visits, giving \(s=6\).

This again contradicts Lemma 6. Hence \(9\) recurs. \(\square\)

Combining this with the granted recurrence of \(6\) and Proposition 1 gives

\[
\boxed{W_2\Longrightarrow\{3,4,6,8,9\}\subseteq\mathcal R.}
\tag{13}
\]

In particular, an unconditional consequence is

\[
\boxed{5\in\mathcal R
\quad\text{or}\quad
\{6,8,9\}\subseteq\mathcal R.}
\]

**4. Counting forces a quadratic separation of the emitter counters**

**Theorem 8 — CORRECT.** Under \(W_2\),

\[
C_N(4)=O\!\left(\sqrt{C_N(3)}\right).
\tag{14}
\]

Furthermore,

\[
\#\{p\le x:\ p\text{ prime},\ \mu(p^2)\ne2\}=O(\sqrt{x}).
\tag{15}
\]

Finite initial exceptions are absorbed into the constants.

*Proof.* Write

\[
U=C_N(3),\qquad V=C_N(4),\qquad W=C_N(6),\qquad L=\min(U,V).
\]

All three counts tend to infinity.

**Step 1: bound \(V\) and \(W\) in terms of \(U\).**

Every sufficiently large prime \(p\le V\) has already been supplied by \(4\). Its first occurrence produces \(3\). The offsets in (2) ensure that these occurrences of \(3\) are already within the prefix through \(N\). Hence, for a fixed constant \(K\),

\[
\pi(V)\le U+K.
\tag{16}
\]

For \(6\), every sufficiently large prime is absent from its output stream: its two occurrences are already supplied by \(3,4\).

At the last visit to \(6\) through time \(N\), its successor is at least \(W\). The only proper divisor of \(6\) that is at least \(3\) is \(3\). The Slot Lemma therefore bounds the number of missing sufficiently large primes up to \(W\) by \(U\). Increasing \(K\) if necessary,

\[
\pi(W)\le U+K.
\tag{17}
\]

The elementary Chebyshev bounds

\[
c\,\frac{x}{\log x}\le\pi(x)\le C\,\frac{x}{\log x}
\tag{18}
\]

then imply

\[
V+W=O(U\log U).
\tag{19}
\]

**Step 2: count first occurrences of semiprimes whose primes have finished.**

Choose a fixed prime threshold \(Q\) beyond the necessary exceptions and cutoff. Put

\[
R(L)=\#\{p:Q<p\le L,\ p\text{ prime}\}.
\]

For distinct primes \(p,q\) counted by \(R(L)\), both have completed their two occurrences by time \(N\).

The first occurrence of \(pq\) must precede the later of those two completion times. Otherwise its successor would be

\[
3+2+2=7,
\]

which is forbidden. Its successor is therefore already within the prefix through \(N\).

At its first occurrence, its successor is one of \(3,4,6\): the possible range is \(3,\ldots,7\), with \(5,7\) excluded. Distinct products give distinct successor positions. Consequently,

\[
\binom{R(L)}2\le U+V+W.
\tag{20}
\]

Using (18) and (19),

\[
\frac{L^2}{(\log L)^2}=O(U\log U).
\tag{21}
\]

If \(V\ge U\) at arbitrarily large times, then \(L=U\), and (21) would give

\[
U=O((\log U)^3),
\]

which is impossible as \(U\to\infty\). Thus eventually \(V<U\), and (21) yields

\[
V=O\!\left(\sqrt U\,(\log U)^{3/2}\right).
\tag{22}
\]

In particular,

\[
\frac{U}{V}\longrightarrow\infty.
\tag{23}
\]

It follows that every sufficiently large prime first occurs after \(3\). Indeed, when \(3\) supplies \(p\), its inclusive count is \(p-2\). If \(4\) had already supplied \(p\), its count would be at least \(p-4\), contradicting (23). Thus \(4\) supplies the second occurrence.

**Step 3: use the exceptional prime-square patterns to remove the logarithms.**

Let

\[
E(x)=\#\{p\le x:\ p>Q,\ \mu(p^2)\ne2\}.
\]

By Proposition 2, each prime counted by \(E(x)\) has a second occurrence of \(p^2\) producing \(4\) before the first occurrence of \(p\).

Take \(N_x\) to be the time of the \(x\)-th visit to \(3\), for integer \(x\). Every prime \(p\le x\) has appeared by then. The corresponding occurrences of \(4\) are distinct, so

\[
E(x)\le C_{N_x}(4).
\]

Equation (22) gives

\[
E(x)=O\!\left(\sqrt x\,(\log x)^{3/2}\right).
\tag{24}
\]

The bounds (18) imply that some fixed \(\delta>0\) satisfies

\[
\#\{p:\delta x<p\le x\}\gg \frac{x}{\log x}.
\]

The exceptional count in (24) is smaller than this. Therefore, for every sufficiently large \(x\), there is a prime

\[
\delta x<p\le x,\qquad \mu(p^2)=2.
\tag{25}
\]

Apply this with \(x=V\). Such a prime has completed both occurrences by time \(N\).

Its square has exactly two occurrences, both supplied by the emitters. Proposition 2 places its first occurrence before the second occurrence of \(p\). Since \(3\) supplies the first occurrence of \(p\), the first occurrence of \(p^2\) must also be supplied by \(3\). Hence \(3\) has already emitted \(p^2\) by time \(N\), giving

\[
U+2\ge p^2>\delta^2V^2.
\]

This proves (14). Applying (14) at \(N_x\) improves (24) to (15). \(\square\)

For completeness, the prime estimates used here need no hypothesis about this sequence. One elementary derivation is as follows. With

\[
\vartheta(x)=\sum_{p\le x}\log p,\qquad
\psi(x)=\sum_{p^k\le x}\log p,
\]

central binomial coefficients give \(\vartheta(x)=O(x)\), by bounding prime products over dyadic intervals. Also,

\[
\binom{2n}{n}\mid\operatorname{lcm}(1,\ldots,2n),
\]

because each prime-adic valuation of the binomial coefficient is at most the number of powers of that prime up to \(2n\). Therefore

\[
\psi(2n)\ge 2n\log2-\log(2n+1).
\]

Since \(\psi(x)-\vartheta(x)=O(\sqrt x\log x)\), this gives \(\vartheta(x)\gg x\). Finally,

\[
\pi(x)\ge\frac{\vartheta(x)}{\log x},
\qquad
\pi(x)\le\sqrt x+\frac{2\vartheta(x)}{\log x},
\]

which proves (18).

Two useful ordering consequences are now explicit:

- For each fixed sufficiently large prime \(p\), almost every prime \(q\) satisfies
  \[
  A(q)<t_1(pq)<B(q)<t_2(pq).
  \tag{26}
  \]
- Apart from \(O(\sqrt x)\) primes \(p\le x\), the prime-square ordering is
  \[
  A(p)<A(p^2)<B(p)<B(p^2).
  \tag{27}
  \]

Here \(t_j(v)\) denotes the \(j\)-th occurrence of \(v\).

**5. Other suggested shapes and the remaining obstruction**

For a fixed sufficiently large prime \(p\), put \(m=\mu(p^2)\). At the first occurrence \(t\) of \(p^2q\), for all but finitely many primes \(q\),

\[
a(t+1)=5+m+C_t(q)+C_t(pq).
\tag{28}
\]

The fixed divisors \(p,p^2\) have finished their visits, while Corollary 5 gives

\[
0\le C_t(q)\le2,\qquad 0\le C_t(pq)\le3.
\]

After excluding the finitely occurring values in the resulting fixed interval, the possible successors are:

| \(m\) | Eventual possible successors of the first \(p^2q\) |
|---:|---|
| \(2\) | \(8,9,12\) |
| \(4\) | \(9,12\) |
| \(5\) | \(12,15\) |

These are additional restrictions, but all the listed values belong to \(S\).

The suggested families containing \(3\) or \(4\) behave differently. At their first occurrences,

\[
\begin{aligned}
3q &: \quad 3+C_t(3)+C_t(q),\\
4q &: \quad 5+C_t(4)+C_t(q)+C_t(2q),\\
9q &: \quad 3+C_t(3)+C_t(9)+C_t(q)+C_t(3q).
\end{aligned}
\tag{29}
\]

For \(12q\), the formula likewise contains the growing counts of \(3\) and \(4\). As \(q\) varies, these first-occurrence times tend to infinity, and the displayed recurring-divisor contributions diverge. Thus these families do not directly provide a fixed finite successor set for pigeonhole.

The ordering restrictions themselves are not yet contradictory. For example, the abstract increasing schedules

\[
A(n)=4n,\qquad B(n)=4n^2+2
\]

satisfy

\[
A(q)<A(pq)<B(q)
\]

for every fixed \(p\) and all sufficiently large \(q\), simultaneously for any fixed finite collection of \(p\)'s. This is only an illustration of compatibility of those inequalities, **not** a sequence satisfying the recurrence.

The precise remaining gap is:

\[
\boxed{\text{No argument here rules out the required separation }
C_N(4)=O(\sqrt{C_N(3)}).}
\]

Likewise, the newly forced recurring values do not provide a third emitter:

\[
3\mid6,\qquad4\mid8,\qquad3\mid9,
\]

and those proper divisors already recur. Thus (13) is compatible with \(\mathcal E=\{3,4\}\).

**6. Audit of the request and tempting shortcuts**

| Line or inference | Verdict | Explanation |
|---|---|---|
| Request: excluding \(W_2\) is equivalent to proving recurrence of \(5\). | **CORRECT** | This follows from the granted prime-successor implication and the emitter budget. |
| Lines 27–29: the prime occurrences are controlled by the two emitter counters. | **CORRECT, with an indexing clarification** | The inclusive counts at the emitting visits are \(q-2\) and \(q-4\). The counts strictly before those visits are \(q-3\) and \(q-5\). |
| Lines 29–31: combining several fixed multipliers might force incompatible orderings. | **GAP as a proposed proof** | Corollary 5 strengthens the orderings, but no contradiction follows. The quadratic separation theorem explains how very wide intervals can arise. |
| Lines 32–33: “\(p^2\) (successor \(3+C(p)+C(p^2)\)).” | **NOTATION GAP; WRONG for inclusive \(C_t\)** | The inclusive formula is \(2+C_t(p)+C_t(p^2)\). With both counts taken strictly before the current visit, the constant \(3\) is correct. |
| Same square formula, interpreted inclusively. | **Counterexample** | At \(t=19\), \(a(t)=9\), \(C_{19}(3)=3\), \(C_{19}(9)=1\), and \(a(20)=6\), not \(7\). |
| Lines 35–36: “Every occurrence of a prime is after \(3\) or \(4\).” | **GAP without the size qualifier** | Under \(W_2\), this holds for every sufficiently large prime. Small exceptional primes must be excluded. |
| “If \(9\) does not recur, Proposition 2 immediately gives \(\mu(p^2)=2\).” | **GAP** | The four-visit case remains. The \(p^3\) argument using Lemma 6 eliminates it. |
| “Every value outside \(S\) is nonrecurring, so eventually every term lies in \(S\).” | **WRONG inference** | Infinitely many different nonrecurring values can occur at arbitrarily late times. The proofs use only finite forbidden sets. |
| “Recurrence of \(6,8,9\) supplies another emitter.” | **WRONG inference** | Each has a recurring proper divisor among \(3,4\). |
| “Both counters diverge, so their ratio cannot tend to infinity.” | **WRONG inference** | Divergence of both counters does not bound their ratio. A further dynamical argument is required. |

**7. Numerical verification**

**Numerical only.** A fresh program generated **20,001 terms** from the divisor-count identity. A separate implementation counting eligible earlier indices directly agreed on all first **3,000 terms**.

The following finite checks passed:

| Check | Verified count |
|---|---:|
| Divisor identity, \(2\le t\le20{,}000\) | 19,999 transitions |
| Odd-prime-power successor formula | 4,874 transitions |
| Product of two distinct odd primes | 3,458 transitions |
| Twice an odd prime | 2,350 transitions |
| Formula at visits to \(3\) | 233 |
| Formula at visits to \(4\) | 187 |
| Formula at visits to \(6\) | 172 |
| Formula at visits to \(8\) | 151 |
| Formula at visits to \(9\) | 145 |

Finite enumeration also reproduced:

- all three prime-square patterns in Proposition 2;
- all seven sum-count patterns in Lemma 3;
- the two fixed-prime semiprime patterns in Corollary 5;
- the obstruction in Lemma 6.

A separate search tracking two ordered emitter streams through \(p,p^2,p^3,p^4\), while forbidding \(9\), exhausted **652 reachable states** without a completion. This helped locate the proof in Section 3; the mathematical proof does not depend on trusting that search.

The principal reproducible artifacts (not included here) were:

- `verify_w2.py` and `verify_w2_results.json`;
- `power_spike.py` and `power_spike_results.json`;
- `power_no9_spike.py` and `power_no9_results.json`;
- `exclusions_spike.py` and `exclusions_results.json`.

The actual-sequence checks verify finite identities. The state searches verify only the stated local constraints. Neither establishes lifetime behavior by numerical extrapolation.

**8. Scope and unresolved target**

**Proved:** \(W_2\) forces recurrence of \(8\) and \(9\), the multiplicity classifications above, quadratic separation of the emitter counters, and only \(O(\sqrt x)\) exceptional prime squares through \(x\).

**Unresolved here:** \(5\) occurs infinitely often, equivalently the impossibility of \(W_2\). The missing step is to contradict the derived counter separation, force a recurring value outside \(3\mathbb N\cup4\mathbb N\), or force third occurrences of infinitely many primes.

Our notes and unrelated review files were not read (blind condition). No Lean verification or external prior-work search was performed, and no novelty claim is made.