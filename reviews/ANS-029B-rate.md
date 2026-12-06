> **Public-export note.** This report was written by an independent AI model (OpenAI Codex, model gpt-6-astra as reported by its CLI), not a human. Its §4–§9 were checked by Claude (`ANS-032-claude-referee-of-ANS-029-031.md`): correct; the Chen step rests on the statement of Friedlander–Iwaniec, Opera de Cribro Thm 25.11, as quoted by Garcia–Luca–Shi–Udell (checked), not on the primary source. **§2–§3 beyond the formulas used and §10–§15 have not been refereed.** Line references to the request and to earlier reports refer to their first versions. References to the request are replaced by short descriptions; remarks about the computing environment are removed; the mathematics is unchanged.

**ANS-029B — Forced arrival states, sparse nonclosed semiprimes, and the limits of density arguments**

The \(W_2\) hypothesis remains unresolved. However, the scenario
\[
j(p)=1\qquad\text{for every sufficiently large prime }p
\]
can be excluded.

More precisely, the results below prove, conditional on \(W_2\), that
\[
\boxed{\#\{p\le X:j(p)\ge2\}\gg \frac{X}{\log^2X}.}
\]
The argument combines a new counting consequence of the existing visit tables with the linear-form version of Chen’s theorem. It does **not** prove that \(j(p)\ge2\) for a positive relative density of primes.

The proposed assertion that every positive-density set of prime pairs must contain a pair producing a prime or twice a prime is **false**. It remains false if all semiprimes are added to the forbidden outputs.

All sequence-theoretic proofs below assume \(W_2\). Numerical results concern the actual sequence through \(N=1{,}000{,}000\), without imposing \(W_2\).

---

**1. Definitions, quantifiers, and inherited inputs**

Write
\[
C_t(x)=\#\{i\le t:a(i)=x\},\qquad
\mu(x)=C_\infty(x),\qquad
F_t(y)=\sum_{d\mid y}C_t(d).
\]
Then
\[
a(t+1)=F_t(a(t))-1\qquad(t\ge2).
\]
After the initial segment,
\[
C_t(1)=3,\qquad C_t(2)=2.
\]

Set
\[
U=C_t(3),\quad V=C_t(4),\quad W=C_t(6),\quad
R=C_t(8),\quad Z=C_t(9),\quad T=C_t(12),
\]
and
\[
S=3\mathbb N_{>0}\cup4\mathbb N_{>0}.
\]

An \(A\)-arrival is a delivery from \(3\), a \(B\)-arrival a delivery from \(4\), and an \(E\)-arrival any other delivery. For \(m\ge5\), the two compulsory arrivals satisfy
\[
U_{A(m)}=m-2,\qquad V_{B(m)}=m-4.
\]
Call \(m\) **closed** when \(\mu(m)=2\); its visits are then precisely its two compulsory arrivals.

I use the following established conclusions of [ANS-027A](../reviews/ANS-027A.md), especially Lemmas 1–3 and Theorem 4:

* Every fixed \(x\notin S\) has finite multiplicity.
* There is \(P_0\) such that sufficiently large primes \(r,s\), with \(r\ne s\), satisfy
  \[
  \mu(r)=\mu(2r)=2,\quad
  \mu(r^2)\in\{2,4,5\},\quad
  \mu(rs)\in\{2,6\}.
  \]
* \(V=o(U)\). Consequently, for each fixed \(k\), eventually
  \[
  A(kp)<B(p).
  \]

All statements involving “large primes” below mean that a fixed threshold has first been chosen large enough for these inputs and the finitely many required cutoffs. None of the arguments replaces pointwise finiteness outside \(S\) by a uniform tail assertion.

---

**2. Exact outputs of \(kp\)**

Put \(H_d=C_t(dp)\). At the \(j\)-th visit to \(kp\), \(H_k=j\). Direct enumeration of divisors gives:

| Source | Exact successor at an arbitrary sufficiently late visit |
|---|---|
| \(3p\) | \(2+j+U+C_t(p)\) |
| \(4p\) | \(4+j+V+C_t(p)+C_t(2p)\) |
| \(6p\) | \(4+j+U+W+C_t(p)+C_t(2p)+H_3\) |
| \(8p\) | \(4+j+V+R+C_t(p)+C_t(2p)+H_4\) |
| \(9p\) | \(2+j+U+Z+C_t(p)+H_3\) |
| \(12p\) | \(4+j+U+V+W+T+C_t(p)+C_t(2p)+H_3+H_4+H_6\) |

For all sufficiently large \(p\), at \(A(kp)\),
\[
C_t(p)=C_t(2p)=1
\]
where relevant; at \(B(kp)\), both counts equal \(2\). Thus:

| \(k\) | Output at \(A(kp)\), where \(U=kp-2\) | Output at \(B(kp)\), where \(V=kp-4\) |
|---:|---|---|
| \(3\) | \(3p+j+1\) | \(U+j+4\) |
| \(4\) | \(V+j+6\) | \(4p+j+4\) |
| \(6\) | \(6p+W+H_3+j+4\) | \(U+W+H_3+j+8\) |
| \(8\) | \(V+R+H_4+j+6\) | \(8p+R+H_4+j+4\) |
| \(9\) | \(9p+Z+H_3+j+1\) | \(U+Z+H_3+j+4\) |
| \(12\) | \(12p+V+W+T+H_3+H_4+H_6+j+4\) | \(12p+U+W+T+H_3+H_4+H_6+j+4\) |

The counters in each cell are evaluated at that arrival. The \(A\)- and \(B\)-visit indices need not agree.

Every displayed successor \(x'\ge5\) receives an \(E\)-arrival. Hence it cannot be closed. This is a statement about its **lifetime** multiplicity: the delivered visit need not itself be its third visit.

For \(3p\), earlier visits require two different formulas. If \(t<A(3p)\) is its \(i\)-th visit, then
\[
a(t+1)=
\begin{cases}
U_t+i+2,&t<A(p),\\
U_t+i+3,&A(p)<t<A(3p).
\end{cases}
\]
There is currently no justification for discarding visits before \(A(p)\).

For \(j(p)=1\),
\[
x'=3p+2.
\]
This is odd, is \(2\bmod3\), and therefore belongs neither to \(S\) nor to the set of prime squares. In particular, the “twice a prime” exclusion adds nothing in this particular case.

---

**3. The two-prime families do not automatically have finite offsets**

For distinct primes \(p,q\nmid k\), let
\[
D_k(t)=\sum_{d\mid k}C_t(d).
\]
At the \(j\)-th visit to \(kpq\), the exact formula is
\[
\boxed{
a(t+1)=D_k(t)-1+j
+\sum_{d\mid k}\bigl(C_t(dp)+C_t(dq)\bigr)
+\sum_{\substack{d\mid k\\d<k}}C_t(dpq).
}
\tag{1}
\]

For example, at \(A(3pq)\),
\[
a(t+1)=3pq+j+C_t(p)+C_t(q)+C_t(3p)+C_t(3q)+C_t(pq).
\tag{2}
\]
At \(B(4pq)\),
\[
\begin{aligned}
a(t+1)=4pq+j
&+C_t(p)+C_t(2p)+C_t(4p)\\
&+C_t(q)+C_t(2q)+C_t(4q)\\
&+C_t(pq)+C_t(2pq).
\end{aligned}
\tag{3}
\]

**GAP in the request:** “\(kpq+c\) with \(c\) from a finite set” requires an additional bounded-state theorem. Equations (2)–(3) contain counters that have not been uniformly bounded. Even fixing \(j\) does not remove them.

The density discussion below therefore treats fixed finite offset sets as an explicit additional assumption, not an established description of all these arrivals.

---

**4. Complete compulsory labels for squares and semiprimes**

These labels are important because scalar count arrays alone can conceal an additional arrival.

For a large prime \(r\), the square histories are:

| \(\mu(r^2)\) | Complete possible labelled successor histories |
|---:|---|
| \(2\) | \(4_A,6_B\) |
| \(4\) | \(3_E,4_E,6_A,8_B\) |
| \(5\) | \(3_E,4_E,6_A,8_B,9_E\) |
| \(5\) | \(3_E,4_E,6_A,8_E,9_B\) |
| \(5\) | \(3_E,4_E,6_E,8_A,9_B\) |

The corresponding \(C(r)\)-arrays are
\[
(1,2),\qquad(0,0,1,2),\qquad(0,0,1,2,2).
\]
An \(A(r^2)\)-arrival requires \(C(r)\ge1\), and a \(B(r^2)\)-arrival requires \(C(r)=2\). Placing both compulsory labels in these arrays gives exactly the displayed possibilities.

In particular, **one must not assert \(A(r^2)<B(r)\) in every branch**. The last row permits \(B(r)<A(r^2)\).

For sufficiently large distinct primes \(r<s\), the semiprime histories are:

| \(\mu(rs)\) | Complete possible labelled successor histories |
|---:|---|
| \(2\) | \(6_A,8_B\) |
| \(6\) | \(3_E,4_E,6_E,8_A,9_E,12_B\) |
| \(6\) | \(3_E,4_E,6_E,8_E,9_A,12_B\) |

Here the six-visit count-sum array is
\[
C(r)+C(s)=(0,0,1,2,2,4).
\]
At \(A(rs)\), both primes have appeared, so this arrival is fourth or fifth. At \(B(rs)\), both primes have completed their two visits, forcing the sixth visit.

These arguments establish the labels from the inherited scalar tables; they do not assume global extendibility of every surviving row.

---

**5. PROVED: temporal closure of semiprimes and sharper clock bounds**

For all sufficiently large primes \(r<s\),
\[
\boxed{A(rs)<B(s).}
\tag{4}
\]

Indeed, at \(A(rs)\) the prime-count sum is \(3\) in the closed branch and \(2\) in the six-visit branch. After \(B(s)\), it would be \(4\).

Moreover,
\[
\boxed{
\mu(rs)=2\iff B(r)<A(rs),\qquad
\mu(rs)=6\iff A(rs)<B(r).
}
\tag{5}
\]
The closed branch has prime-count sum \(3\) at \(A(rs)\), so precisely the smaller prime has completed. The six-visit branch has sum \(2\), so neither has completed.

If
\[
H(r)=U_{B(r)}+2,
\]
this gives the exact threshold description
\[
\mu(rs)=
\begin{cases}
6,&rs\le H(r),\\
2,&rs>H(r).
\end{cases}
\qquad(P_0\le r<s).
\tag{6}
\]

Every \(E\)-arrival to a six-visit semiprime occurs before \(B(r)\). After \(B(r)\), the prime-count sum is \(3\), or subsequently \(4\); the only visit with sum \(4\) is the compulsory \(B(rs)\).

Consequently, at a sufficiently late \(E\)-arrival to \(rs\),
\[
\boxed{r>V+4.}
\tag{7}
\]

There are also absolute positive constants \(c,C\), depending only on the fixed sequence and cutoffs, such that eventually
\[
\boxed{
c\frac{\sqrt U}{\log(U+2)}\le V\le C\sqrt U.
}
\tag{8}
\]

**Proof of the upper bound.** Choose consecutive large primes \(r<s\le V+3\), both comparable to \(V\), using Bertrand’s postulate twice. The arrival \(B(s)\) has already occurred. By (4),
\[
U\ge rs-2\gg V^2.
\]
The \(+3\) avoids the possible boundary case in which the current \(4\) has not yet delivered its successor.

**Proof of the lower bound.** Every sufficiently large prime square \(r^2\) supplies a \(4\) no later than one step after \(A(r^2)\): either its closed first visit outputs \(4\), or its second early \(E\)-visit does. Distinct squares supply distinct occurrences of \(4\). Thus
\[
V\ge \pi(\sqrt{U+2})-O(1),
\]
where the constant includes the fixed cutoff and possible pending boundary outputs. Chebyshev’s lower bound gives (8). ∎

---

**6. PROVED: nonclosed rough semiprimes are exceptionally sparse**

Define
\[
\mathcal E_2(Y)=
\{n\le Y:\Omega(n)=2,\ \text{all prime factors of }n\ge P_0,\ \mu(n)>2\}.
\]
Prime factors are counted with multiplicity.

Then
\[
\boxed{\#\mathcal E_2(Y)=O(Y^{1/4}).}
\tag{9}
\]

**Proof.** Write \(n=rs\), allowing \(r=s\), with \(r\le s\). Every nonclosed square or semiprime in the tables has a second \(E\)-visit that outputs \(4\) while neither prime factor has yet appeared. This occurrence of \(4\) is strictly before \(A(r)\).

Since \(r\le\sqrt Y\), all these distinct occurrences of \(4\) precede
\[
A(\lceil\sqrt Y\rceil).
\]
At that time \(U=\lceil\sqrt Y\rceil-2\), so (8) gives
\[
\#\mathcal E_2(Y)
\le V_{A(\lceil\sqrt Y\rceil)}
=O(Y^{1/4}).
\]
∎

A stronger parameterized version is
\[
\#\{rs:\ P_0\le r\le X,\ r\le s,\ \mu(rs)>2\}
\le V_{A(\lceil X\rceil)}
=O(\sqrt X).
\tag{10}
\]
The larger factor is unrestricted.

Thus almost all semiprimes with both factors beyond the fixed cutoff are closed, with an explicit power-saving bound on the exceptions. This conclusion does not cover semiprimes with a prime factor below \(P_0\).

---

**7. PROVED: \(A(3p)\) cannot always be the first visit**

Let
\[
j(p)=C_{A(3p)}(3p).
\]

The linear-form version of Chen’s theorem supplies a constant \(c_0>0\) such that, for all sufficiently large \(X\), at least
\[
c_0\frac{X}{\log^2X}
\]
primes \(p\le X\) have
\[
\Omega(3p+2)\le2,
\]
with every prime factor of \(3p+2\) exceeding \(X^{3/11}\). This is the specialization \(a=3,b=2,c=1\) of the Chen–Friedlander–Iwaniec theorem stated as Theorem 6 in Garcia–Luca–Shi–Udell, citing *Opera de Cribro*, Theorem 25.11. Its coprimality and parity hypotheses hold because \(3,2,1\) are pairwise coprime and \(2\mid6\). [Published-paper manuscript, Theorem 6](https://arxiv.org/pdf/1906.05927#page=7).

Suppose such a prime has \(j(p)=1\). Its compulsory \(A(3p)\)-arrival outputs \(3p+2\) as an \(E\)-delivery.

* If \(3p+2\) is prime, it is closed, which is impossible.
* It cannot be a square, since it is \(2\bmod3\).
* Otherwise it must belong to \(\mathcal E_2(3X+2)\), once \(X\) is large enough.

The map \(p\mapsto3p+2\) is injective. Therefore at most \(O(X^{1/4})\) of the Chen primes can have \(j(p)=1\). It follows that
\[
\boxed{
\#\{p\le X:j(p)\ge2\}
\ge c_0\frac{X}{\log^2X}-O(X^{1/4})
\gg\frac{X}{\log^2X}.
}
\tag{11}
\]

This is an unconditional number-theoretic deduction under the sequence hypothesis \(W_2\). No conjecture about simultaneous primes is used.

It excludes eventual universal first arrival. It leaves open whether \(j(p)=1\) can hold on a positive-relative-density set, or even a relative-density-one set.

---

**8. Uniform restrictions on the outputs of all six families**

A useful general estimate controls the unbounded counters without freezing them.

For a source \(y\ne3,4\), write
\[
J=C_t(y),\qquad D_t(y)=\sum_{\substack{d\mid y\\d<y}}C_t(d).
\]
Its successive outputs strictly increase. Apart from a fixed finite initial contribution, none can be a prime at least \(5\): a large prime is closed, and each exceptional small prime eventually disappears.

If \(w\) is its last output through the visit under consideration, its \(J\) distinct outputs lie in \([1,w]\), and
\[
w-J=D_s(y)-1\le D_t(y)-1
\]
at that last visit \(s\). Therefore
\[
\pi(w)\le D_t(y)+O(1).
\]
Chebyshev’s bound yields the uniform estimate
\[
\boxed{
J,\ w\ll (D_t(y)+1)\log(D_t(y)+2).
}
\tag{12}
\]

Inducting over the divisor lattices of the six families gives, uniformly in sufficiently large \(p\),
\[
a(t+1)\ll U\log^3(U+2)
\tag{13}
\]
at visits to \(kp\), \(k\in\{3,6,9,12\}\). Here all divisors have at most four prime factors; each induction step introduces at most one logarithm.

For \(4p\) and \(8p\), their divisors contain no \(3\), and the stronger estimates are
\[
a(t+1)\ll V\log(V+2)\quad(4p),
\]
\[
a(t+1)\ll V\log^2(V+2)\quad(8p).
\tag{14}
\]
For example, \(C_t(8)\) and \(C_t(4p)\) are \(O(V\log V)\), which proves the second estimate using (12).

These estimates and the temporal tables give the following exhaustive restrictions **within the prime-square and large-factor semiprime shapes**.

| Source family | If its output is a large prime square \(r^2\) | If its output is \(rs\), \(P_0\le r<s\) |
|---|---|---|
| \(3p,6p,9p,12p\) | It is the third visit; next output \(6\); history \(3_E,4_E,6_E,8_A,9_B\) | It is the fourth visit; next output \(8\); history \(3_E,4_E,6_E,8_E,9_A,12_B\) |
| \(4p,8p\) | It is the fourth visit; next output \(8\); history \(3_E,4_E,6_A,8_E,9_B\) | Impossible |

**Proof for \(3\mid k\).** Its output \(z\) satisfies \(z>U+2\), so \(A(z)\) is still in the future. By (13), \(\sqrt z<U+2\) eventually.

If \(z=r^2\), \(A(r)\) has occurred. The square table permits an \(E\)-arrival after \(A(r)\) but before \(A(r^2)\) only in its last five-visit row, at visit three.

If \(z=rs\), \(r<s\), then \(A(r)\) has occurred. If \(s>U+2\), (13) gives
\[
r<\frac{z}{U+2}\ll\log^3(U+2)<V+4,
\]
using the lower bound in (8). This contradicts (7). Hence both \(A(r)\) and \(A(s)\) have occurred. The \(E\)-arrival before \(A(rs)\) must consequently be the fourth visit.

**Proof for \(k=4,8\).** Here
\[
V+4<z<U+2
\]
eventually, by the exact formulas, (14), and \(U\gg V^2\). Thus \(A(z)\) has occurred and \(B(z)\) has not.

For a semiprime \(rs=z\), its smaller factor satisfies
\[
r\le\sqrt z<V+4,
\]
contradicting (7). For a square, the only remaining \(E\)-arrival between its compulsory arrivals is the fourth visit in the indicated five-visit history. ∎

These are uniform history restrictions, not a proof that every output lies in \(S\). Outputs with at least three prime factors, and semiprimes involving the fixed exceptional small primes, remain uncontrolled by this table.

For the special first-arrival case, if \(3p+2=rs\) with both factors large, the forced chain is
\[
3\longrightarrow3p\longrightarrow rs\longrightarrow8,
\]
and the complete history of \(rs\) is
\[
3_E,4_E,6_E,8_E,9_A,12_B.
\]

---

**9. What determines \(j(p)\), and who can supply earlier visits?**

For sufficiently large \(p\), \(A(3p)<B(3p)\). Therefore
\[
\boxed{
j(p)-1=\#\{\text{\(E\)-arrivals to \(3p\) before \(A(3p)\)}\}.
}
\tag{15}
\]

An earlier arrival at position \(t\), supplied by \(y=a(t-1)\), satisfies
\[
\boxed{
F_{t-1}(y)=3p+1,\qquad U_{t-1}<3p-2.
}
\tag{16}
\]
The equation concerns the **sum of divisor counters**, not \(C_{t-1}(y)\).

After a fixed cutoff, \(y\) is a composite other than \(4\). Large primes only output \(3,4\); exceptional primes have finished; the sources \(3,4\) are the compulsory streams.

Some exact supplier constraints are:

| Supplier \(y\) | Necessary equation at its supplying visit |
|---|---|
| \(6\) | \(U+C(6)=3p-4\) |
| \(8\) | \(V+C(8)=3p-4\) |
| \(9\) | \(U+C(9)=3p-2\) |
| \(12\) | \(U+V+C(6)+C(12)=3p-4\) |
| \(3q\), large prime \(q\) | \(U+C(q)+C(3q)=3p-2\) |
| \(4q\), large prime \(q\) | \(V+C(q)+C(2q)+C(4q)=3p-4\) |

For a general odd composite divisible by \(3\),
\[
U+C(y)\le3p-2;
\]
for an even composite divisible by \(3\),
\[
U+C(y)\le3p-4.
\]
Additional proper divisors only strengthen these inequalities.

There is also a uniform restriction on suppliers outside \(S\):

\[
\boxed{
\forall r\ \exists M_r<\infty:
\quad y\notin S,\ \Omega(y)\le r
\Longrightarrow
\mu(y)\le M_r
\text{ and every successor of }y\le2^rM_r.
}
\tag{17}
\]

**Proof.** Induct on \(r\), including \(1\) in the base case. Suppose proper-divisor multiplicities are bounded by \(M_{r-1}\). Their total is at most
\[
D=(2^r-1)M_{r-1}.
\]
At successive visits to \(y\), outputs have the form
\[
i+P_i-1,\qquad 0\le P_i\le D,
\]
with \(P_i\) nondecreasing.

Among \(2D+3\) visits, some three consecutive visits have constant \(P_i\): there are at most \(D+1\) constant blocks. Their outputs are three consecutive integers. The set \(S\) contains no three consecutive integers, so one output lies outside \(S\), and is at most \(3D+2\).

Only finitely many occurrences of this fixed finite set exist under \(W_2\). Hence only finitely many sources can have \(2D+3\) visits. Each exceptional source is itself outside \(S\), so has finite lifetime multiplicity. Taking their maximum completes the induction. The successor bound follows by summing at most \(2^r\) bounded divisor counts. ∎

Thus suppliers of arbitrarily large \(3p\), if outside \(S\), must have unbounded factor complexity. Suppliers in \(S\), including fixed values such as \(6,8,9,12\), are not excluded.

Finally, (12) applied to \(3p\) at \(A(3p)\) gives
\[
\boxed{j(p)=O(p\log p).}
\tag{18}
\]
This is an upper bound, not a determination of \(j(p)\).

---

**10. Why arbitrary positive-density arguments fail**

There is a simple positive-density counterexample:
\[
p\equiv256\pmod{385}
\quad\Longrightarrow\quad
3p+2\equiv0\pmod{5\cdot7\cdot11}.
\]
Since \(\gcd(256,385)=1\), these primes have relative density
\[
1/\varphi(385)=1/240.
\]
For all sufficiently large such primes, \(3p+2\) is neither prime nor semiprime, and is odd.

For ordered prime pairs, take
\[
p\equiv1\pmod{385},\qquad q\equiv256\pmod{385}.
\]
This has relative density \(1/240^2\), and \(3pq+2\) again has the three distinct prime divisors \(5,7,11\). The densities follow from the prime number theorem in fixed arithmetic progressions. [Kedlaya, Theorem 5](https://kskedlaya.org/18.785/dirichlet.pdf).

In fact, the avoiding sets can have relative density **one**.

Fix \(k>0,c\ne0\), and consider primes \(p,q\in(X,2X]\). For a fixed prime \(\ell\nmid kc\), exactly a fraction
\[
\frac1{\ell-1}
\]
of the invertible residue pairs satisfy
\[
kpq+c\equiv0\pmod\ell.
\]
For any fixed finite collection of such \(\ell\), these divisibility events are independent under uniform residue pairs, by the Chinese remainder theorem. Prime equidistribution gives that limiting residue distribution.

Consequently, the limiting upper proportion for which \(kpq+c\) is prime or twice prime is at most
\[
\prod_{\substack{\ell\le z\\\ell\nmid2kc}}
\left(1-\frac1{\ell-1}\right),
\]
which tends to zero as \(z\to\infty\).

More generally, let \(Z_z\) count these distinct small prime divisors. Its limiting mean tends to infinity and its variance is at most its mean. For each fixed \(R\), Chebyshev’s inequality gives
\[
\Pr(Z_z\le R)\longrightarrow0.
\]
Thus
\[
\boxed{
\frac{\#\{(p,q):\Omega(kpq+c)\le R\}}
{\#\{(p,q)\}}
\longrightarrow0
}
\tag{19}
\]
for every fixed \(R\). The same argument applies to \(kp+c\), and finite unions of fixed forms still have density zero.

Therefore:

* Prime and twice-prime outputs cannot intersect every positive-density parameter set.
* Adding all semiprimes, or all fixed-order almost-primes, does not repair the assertion.
* Several fixed families simultaneously do not repair it.
* A lower bound for almost-prime outputs need not represent a positive proportion of all prime inputs.

Bombieri–Vinogradov controls averages over arithmetic progressions; it does not supply intersections with arbitrary dense subsets. [Kedlaya’s statement](https://kskedlaya.org/18.785/bombieri.pdf). No strengthening of distribution estimates can imply the false arbitrary-dense-set assertion above.

This explains the distinction between (11) and a positive-density conclusion: Chen supplies enough candidates to defeat the \(O(X^{1/4})\) exceptional set, but only on the scale \(X/\log^2X\).

---

**11. How much closure would suffice?**

Let \(\mathcal T_X\) be a parameter universe and
\[
\mathcal C_X=\{\theta\in\mathcal T_X:\text{the corresponding output is closed}\}.
\]
To force intersection with **every** subset of size at least \(\delta|\mathcal T_X|\), one needs
\[
|\mathcal T_X\setminus\mathcal C_X|<\delta|\mathcal T_X|.
\tag{20}
\]
To handle every fixed \(\delta>0\), closure must have relative density one **after pulling back to the parameter universe**.

Ambient density alone is insufficient. For an injective affine output \(kp+c=O(X)\), an exception bound
\[
o(X/\log X)
\]
would suffice to control almost all prime inputs; merely \(o(X)\) would not. For fixed-offset products with \(p,q\asymp X\), the corresponding sufficient scale is
\[
o(X^2/\log^2X).
\]

The statement “all separated values outside \(S\) are closed,” interpreted with quantifiers
\[
\forall m\ \exists Q(m)\ \forall q>Q(m),
\]
does not itself give such estimates. An unrestricted threshold \(Q(m)\) gives no uniform coverage of growing parameter boxes or shifted outputs.

This assessment concerns precisely the separated-parameter assertion quoted in the present request.

---

**12. Uniform tail membership in \(S\), residues, and delivery counts**

Under \(W_2\), the following are equivalent:

1. After some time, every \(E\)-output belongs to \(S\).
2. Every sufficiently large integer outside \(S\) is closed.

**Proof.** For \(1\Rightarrow2\), choose the value cutoff beyond every value in the finite exceptional prefix. A larger value outside \(S\) can receive only its two compulsory arrivals.

For \(2\Rightarrow1\), large values outside \(S\) cannot receive \(E\)-arrivals because they are closed. The remaining finitely many values outside \(S\) eventually disappear. ∎

Neither assertion has been proved here. Pointwise finiteness establishes neither.

If the output at \(A(3p)\) belongs to \(S\), its index satisfies exactly
\[
\boxed{
j(p)\equiv2\pmod3
\quad\text{or}\quad
j(p)\equiv p-1\pmod4.
}
\tag{21}
\]
In particular, \(j(p)=1\) is excluded in that event.

The sparse set in (9) only controls nonclosed outputs of factor complexity two with large prime factors. It does not show that **all** outputs outside \(S\) lie in a sparse set. Values with at least three prime factors remain a substantial escape.

Let
\[
D(X)=\sum_{\substack{P_0\le p\le X\\p\text{ prime}}}(j(p)-1).
\]
The proved lower bound is
\[
\boxed{D(X)\gg X/\log^2X.}
\tag{22}
\]
A bound \(\gg X/\log X\) would follow from a positive-relative-density theorem for \(j(p)\ge2\), which remains unproved.

Each fixed supplier outputs strictly increasingly, so it supplies a given \(3p\) at most once. Consequently, the \(j(p)-1\) earlier suppliers for a fixed target are distinct. But one supplier can serve many different primes \(p\). Equations (16)–(17) do not bound that aggregate capacity sufficiently.

Thus the supplier classification is meaningful, but it does not yet produce a contradiction. Even the elementary time budget \(N\ge U\) accommodates the proved demand; no quadratic time estimate is needed for this conclusion.

---

**13. Numerical results: the actual sequence through \(10^6\)**

I independently generated \(1{,}000{,}001\) terms, retaining the extra term to record successors through \(N=1{,}000{,}000\).

Executed verification:

| Check | Result |
|---|---:|
| Direct computation using the original eligible-index definition | First 2,000 terms agree |
| Independent divisor-list verification | All 999,999 transitions, \(2\le t\le N\), agree |
| Bound \(a(t+1)\le t-1\) | Verified throughout |
| Maximum through \(N\) | 63,231 |
| \(a(N+1)\) | 8,192 |
| \(C_N(1),C_N(2)\) | \(3,2\) |
| \(U_N,V_N,W_N\) | \(3455,2805,2419\) |
| \(C_N(5),C_N(8),C_N(9),C_N(12)\) | \(2546,2217,2126,1932\) |

The complete lists contain:

* **1,990 compulsory-arrival records**, with parameters, time, visit index, output, counters, and divisor counts.
* **137,637 earlier-visit records**, linked to their compulsory arrival, with visit time, supplier, output, and \(A/B/E\) label. A visit preceding both compulsory arrivals is intentionally represented in both histories.

Complete files:

* `arrivals.csv` (not included here)
* `earlier_visits.csv` (not included here)
* `numerical_summary.json` (not included here)

Coverage is exhaustive for primes \(p\ge5\), and for distinct primes \(5\le p<q\), in each requested family. The \(A\)-records cover targets at most \(3457\); the \(B\)-records cover targets at most \(2809\).

| Family | Number of \(A\)-arrivals | \(j_A\) range | \(A\)-output range | Number of \(B\)-arrivals | \(j_B\) range | \(B\)-output range |
|---|---:|---:|---:|---:|---:|---:|
| \(3p\) | 188 | 7–109 | 33–3692 | 156 | 4–118 | 27–3650 |
| \(4p\) | 148 | 9–105 | 59–3182 | 124 | 8–123 | 55–3201 |
| \(6p\) | 103 | 6–100 | 111–6366 | 89 | 7–127 | 124–6405 |
| \(8p\) | 81 | 12–100 | 130–5543 | 68 | 14–110 | 163–5502 |
| \(9p\) | 74 | 12–96 | 135–5928 | 62 | 15–115 | 164–5970 |
| \(12p\) | 59 | 14–108 | 368–11346 | 49 | 19–141 | 402–11490 |
| \(3pq\) | 150 | 18–105 | 393–8413 | 119 | 20–117 | 483–8234 |
| \(4pq\) | 107 | 23–101 | 676–9645 | 85 | 32–122 | 851–10157 |
| \(6pq\) | 69 | 27–110 | 1398–15056 | 51 | 42–123 | 1763–14869 |
| \(8pq\) | 48 | 37–104 | 1740–13931 | 37 | 48–118 | 2087–14030 |
| \(9pq\) | 41 | 33–101 | 1562–12179 | 32 | 46–114 | 1905–12589 |
| \(12pq\) | 28 | 43–98 | 3971–23858 | 22 | 54–117 | 4788–23048 |

No compulsory arrival in these records is a first visit.

Selected individual records:

| Target | \(A\)-time | \(j_A\) | \(A\)-output | \(B\)-time | \(j_B\) | \(B\)-output |
|---|---:|---:|---:|---:|---:|---:|
| \(15=3\cdot5\) | 238 | 7 | 33 | 164 | 4 | 27 |
| \(20=4\cdot5\) | 407 | 9 | 59 | 354 | 8 | 55 |
| \(303=3\cdot101\) | 29555 | 34 | 374 | 39805 | 52 | 472 |
| \(404=4\cdot101\) | 45227 | 34 | 468 | 60626 | 50 | 578 |
| \(105=3\cdot5\cdot7\) | 5447 | 18 | 393 | 7562 | 20 | 483 |
| \(140=4\cdot5\cdot7\) | 8793 | 23 | 676 | 12272 | 32 | 851 |
| \(210=6\cdot5\cdot7\) | 16970 | 27 | 1398 | 24223 | 42 | 1763 |
| \(280=8\cdot5\cdot7\) | 26699 | 37 | 1740 | 34990 | 48 | 2087 |
| \(315=9\cdot5\cdot7\) | 31176 | 33 | 1562 | 41852 | 46 | 1905 |
| \(420=12\cdot5\cdot7\) | 48238 | 43 | 3971 | 63677 | 54 | 4788 |

For \(15\), all visits before \(A(15)\) are:

| Visit time | Supplier | Label | Successor |
|---:|---:|:---:|---:|
| 58 | 9 | E | 14 |
| 103 | 14 | E | 20 |
| 130 | 39 | E | 24 |
| 164 | 4 | B | 27 |
| 211 | 22 | E | 29 |
| 235 | 7 | E | 31 |

For \(20\), the earlier supplier list before \(A(20)\) is
\[
21,15,9,8,52,14,26,4,
\]
with the last entry its \(B\)-arrival.

For \(303\), all 33 suppliers before \(A(303)\) are \(E\)-suppliers:
\[
\begin{gathered}
72,126,306,112,345,154,256,152,258,32,50,52,470,6,51,219,10,\\
14,327,501,309,284,573,332,753,1011,323,1077,844,301,22,341,295.
\end{gathered}
\]

For \(105=3\cdot5\cdot7\), all 17 suppliers before its \(A\)-arrival are
\[
36,63,99,32,27,51,9,65,8,77,91,141,115,203,217,699,436.
\]
Between its \(A\)- and \(B\)-arrivals, it receives one further \(E\)-arrival, from \(745\) at time \(7538\).

Among the 188 recorded \(A(3p)\)-arrivals, 183 targets had already been visited before \(A(p)\). This reinforces the need to retain that interval in numerical histories; it does not establish its asymptotic behavior under \(W_2\).

The finite prefix does not satisfy the conditional large-prime counter assumptions. For example, at \(A(303)\),
\[
C(101)=37,\qquad
374=2+34+301+37.
\]
Substituting \(C(101)=1\) into these actual data would be incorrect.

Reproducibility files:

* `sequence.cpp` (not included here): independent generation.
* `audit.py` (not included here): direct-prefix verification, full transition audit, complete exports.
* `verify_formulas.py` (not included here): 4,818 executed exact-integer formula checks.
* `check_labels.py` (not included here): enumeration of compulsory labels in the stated scalar arrays.

The sequence binary has SHA-256
```text
9f4471d29cfea10faad01a3ad5154decfb9c5dfa4dac9f04f1c0cc778ef2f95c
```

---

**14. Line-specific assessment of the request**

| Location in the request | Assessment |
|---|---|
| Lines 17–21: exact arrival outputs and exclusion of closed targets | **CORRECT**, with the sufficiently-large cutoffs and inclusive-counter conventions stated above. |
| Line 22: earlier visits “between \(A(p)\) and \(A(3p)\)” | **GAP** if intended to cover every earlier visit. Visits before \(A(p)\) require a separate case. |
| Lines 24–25: eventual universal \(j(p)=1\) | **EXCLUDED** by (9) and the verified linear-form Chen theorem; the quantitative result is (11). |
| Lines 25–27: contradiction from positive relative density alone | **GAP**. The available Chen deduction has scale \(X/\log^2X\), not \(X/\log X\). |
| Lines 28–29: finitely many offsets for \(kpq\) | **GAP**. Equations (2)–(3) contain unbounded counters. |
| Lines 30–33: primes or twice primes in every dense set of pairs | **WRONG**. Explicit congruence counterexamples and the density-one avoiding sets in (19) disprove it. |
| Line 33: a positive proportion for almost-primes | **WRONG** if the denominator is all prime inputs and the number of factors is fixed. A sifted or weighted denominator is a different assertion. |
| Lines 37–40: eventual \(E\)-outputs in \(S\) | **UNRESOLVED**. It is equivalent to eventual closure of every value outside \(S\), not to pointwise finiteness. |
| Lines 41–42: residue restriction | **CORRECT conditional implication**; its required uniform membership or exceptional-set premise is unproved. |
| Line 43: “source \(y\) has counter \(3p+1\)” | Correct only when “counter” means \(F_t(y)\), the divisor-count sum. It is not generally \(C_t(y)\). |
| Lines 42–44: \(\gg X/\log X\) earlier deliveries | **GAP** without a positive-density theorem. The proved demand is \(\gg X/\log^2X\). |
| Lines 44–45: displayed time comparison | The literal inequality \(U^2\ge9X^2\cdot2\) is false at \(U=3X\). No such estimate is used here. |
| Lines 46–47: numerical request | **COMPLETED** through \(10^6\), with complete arrival and earlier-supplier files. |

---

**15. Search, scope, and remaining status**

On **2026-12-06 JST**, I searched the OEIS/Left to Solve status and the indexed queries

* `"A384336" "infinitely"`
* `site:arxiv.org "A384336"`
* `site:github.com/the-omega-institute/trureturing "A384336"`
* `site:github.com/lefttosolve2/open-math-agents/pull "oeis-a384336"`

The [OEIS entry](https://oeis.org/A384336) and [Left to Solve statement](https://lefttosolve.com/p/oeis-a384336) describe the full recurrence assertion as conjectural. The targeted searches did not surface a matching proof of the conditional results above. This was an indexed search, not an exhaustive repository audit; no priority claim is made.

For the analytic-number-theory step, I located and read the linear-form Chen statement in the published-paper manuscript cited above. Optional arXiv search/HTML endpoints were unavailable, but the PDF was accessible.

The final executed computational audit completed at **2026-12-06 10:43:18 JST**, read from `TZ=Asia/Tokyo date`.

| Conclusion | Status |
|---|---|
| Exact compulsory outputs for all six \(kp\) families | **PROVED** |
| Exact divisor formula for \(kpq\) | **PROVED** |
| Temporal semiprime closure criterion (5)–(7) | **PROVED under \(W_2\)** |
| Clock bounds (8) | **PROVED under \(W_2\)** |
| \(O(Y^{1/4})\) nonclosed rough-semiprime bound | **PROVED under \(W_2\)** |
| \(\#\{p\le X:j(p)\ge2\}\gg X/\log^2X\) | **PROVED under \(W_2\), using the cited unconditional Chen theorem** |
| Arbitrary-dense-set prime/semiprime intersection principle | **FALSE** |
| Uniform low-factor-complexity output histories for all six families | **PROVED under \(W_2\)** |
| Positive relative density of \(j(p)\ge2\) | **UNRESOLVED** |
| Eventual membership of every \(E\)-output in \(S\) | **UNRESOLVED** |
| A contradictory aggregate bound on earlier suppliers | **UNRESOLVED** |
| Actual-sequence arrival and supplier data through \(10^6\) | **NUMERICAL, independently verified** |
| Impossibility of \(W_2\) | **UNRESOLVED** |
