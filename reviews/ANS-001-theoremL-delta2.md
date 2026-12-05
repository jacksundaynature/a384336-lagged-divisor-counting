> **Public-export note.** This referee report was written by an independent AI model (OpenAI Codex, model
> gpt-6-astra as reported by its CLI), not a human. It was asked to referee Theorem L(b), Lemmas M1–M3 and Theorem L′ (notes/02_model.md, notes/03_theorem.md). It refers to the
> **first versions** of the notes; its line numbers refer to those versions, which have since been corrected (each
> correction in `notes/` is marked "corrected after an independent referee report"). The mathematics of the report
> is unchanged; only local file links and remarks about the computing environment were replaced or removed.

**Referee report: Theorem L(b), Lemmas M1–M3, and conditional Theorem L′**

**Verdict: Theorem L(b) is proved after the repairs stated below, but not as written.** M3 contains a false identity, and the proposed justification of 2.7(b) contains a false coverage assertion. Nevertheless, the required window inequality has a short replacement proof. The seed exceptions and the delayed run boundaries also need explicit treatment. Conditional Theorem L′ can be repaired under its stated **uniform** bound \(B\).

All mathematical conclusions below marked **proved** have arguments supplied here, using the unchanged number-theoretic density lemma from the reference proof. Computational findings are separately marked **numerical**.

References and line numbers:

- **M:** `notes/02_model.md` (first version).
- **L:** `notes/03_theorem.md` (first version).
- **S:** `paper/08b_scope.md` of the factor-counting-sequence repository.
- **P:** `paper/08_paper.md` of the factor-counting-sequence repository.

The programs were written directly from the defining recurrence. I did not read the author’s computation programs.

---

**1. Lemma M1 — CORRECT.**

M, line 57:

> “For every value \(x\), \(\#\{t\ge r:a(t)=a(t+1)=x\}\le\max(\delta,1)\).”

**Independent proof.** Suppose first that \(\delta\ge1\), and let \(s\) be the first such time. Then
\[
K_{s-\delta}(x)=x.
\]
If another such time \(t\) satisfies \(t\ge s+\delta\), the index \(s\) belongs to
\[
(s-\delta,t-\delta],
\]
and contributes one to the increase of the counter. Hence
\[
K_{t-\delta}(x)\ge K_{s-\delta}(x)+1=x+1,
\]
contrary to \(a(t+1)=x\). All such times therefore lie among the \(\delta\) integers
\[
s,s+1,\ldots,s+\delta-1.
\]

For \(\delta=0\), two such times \(s<t\) would give
\[
K_t(x)\ge K_s(x)+1,
\]
because the index \(t\) carries \(x\). This again contradicts both counters equalling \(x\).

An additional consequence useful below is that, for \(\delta=2\), all post-seed starts of adjacent repetitions of a fixed value lie in a single interval of two consecutive times.

---

**2. Lemma M2 — GAP in the written proof for \(\delta=0\); the statement is CORRECT for every \(\delta\).**

M, lines 66–70:

> “If \(r\le u<w\), \(a(u)=a(w)=x\) and \(a(u+1)=a(w+1)\), then \(w-u<\delta\).”

> “The index \(u\) carries \(x\) itself. So \(u\notin(u-\delta,w-\delta]\), i.e. \(u>w-\delta\).”

The last implication uses \(u>u-\delta\), which fails when \(\delta=0\).

**Repair and proof.** Equality of the outputs gives
\[
0=K_{w-\delta}(x)-K_{u-\delta}(x)
 =\#\{j\in(u-\delta,w-\delta]:a(j)\mid x\}.
\]
For \(\delta\ge1\), if \(w-u\ge\delta\), the interval contains \(u\), a contradiction. For \(\delta=0\), it contains \(w\), also a contradiction.

For \(\delta=2\), a repeated pair must occur at times \(u,u+1\). Writing the pair as \((x,y)\), the overlapping terms force \(y=x\). Thus:

- only a pair of the form \((v,v)\) can repeat;
- it occurs at most twice;
- among the successors of any collection of visits to a fixed \(v\), the number of occurrences minus the number of distinct outputs is at most **one**.

The last fact will replace the disputed argument in 2.7(b).

---

**3. Lemma M3 — WRONG as stated; repairable.**

M, lines 75–77:

> “Let \(t_1<\cdots<t_k\) be visits to \(v\), and suppose no index in \((t_1-\delta,t_k-\delta]\) carries a proper divisor of \(v\). Then  
> \(a(t_i+1)=a(t_1+1)+\#\{j:t_1-\delta<t_j\le t_i-\delta\}\).”

There are two separate problems.

**First, visits immediately before \(t_1\) are omitted.** This is a genuine error even when the listed visits are consecutive visits.

Take
\[
\delta=2,\qquad r=2,\qquad (a(0),a(1),a(2))=(1,1,1).
\]
The recurrence gives
\[
(a(0),\ldots,a(4))=(1,1,1,1,2).
\]
Choose \(v=1\), \(t_1=2\), \(t_2=3\). The proper-divisor hypothesis is vacuous. The actual outputs are
\[
a(3)=1,\qquad a(4)=2.
\]
But the displayed formula predicts
\[
a(4)=a(3)+\#\{j:0<t_j\le1\}=1.
\]
The missing contribution is the visit at time \(1\).

**Second, the listed times must include every intervening visit.** “Let … be visits” does not state this.

For example, with \(\delta=0\) and seed \((1)\), the prefix is
\[
1,1,2,3,3,4,4,5,3,5.
\]
Choose \(v=3\) and only \(t_1=3,t_2=8\). No proper divisor of \(3\) occurs in \((3,8]\), but the outputs are \(3,5\), whereas the formula predicts \(3,4\). The omitted visit is at time \(4\).

**Corrected identity — proved.** Without any enumeration convention, the valid identity is
\[
\boxed{
a(t_i+1)-a(t_1+1)
=\#\{s:t_1-\delta<s\le t_i-\delta,\ a(s)=v\}.
}
\tag{F}
\]
Indeed, subtract the two counter readings. By the hypothesis, every divisor contribution in their difference comes from \(v\) itself.

Now require \(t_1,\ldots,t_k\) to enumerate **all** visits to \(v\) in \([t_1,t_k]\).

For \(\delta=0,1\), identity (F) gives
\[
a(t_i+1)=a(t_1+1)+(i-1).
\]

For \(\delta=2\), put
\[
e_1=[a(t_1-1)=v],\qquad
e_i=[t_i=t_{i-1}+1]\quad(i\ge2).
\]
Then the correct formula is
\[
\boxed{
y_i=y_1+(i-1)+e_1-e_i,\qquad y_i=a(t_i+1).
}
\tag{F2}
\]
Consequently,
\[
y_i-y_{i-1}=1+e_{i-1}-e_i\in\{0,1,2\}.
\]

This repairs M, lines 80–81, which omit \(e_1\).

**The intended “at most two missing integers” conclusion is correct for a complete block of visits.** A missing integer arises only at a transition \(e_{i-1}=1,e_i=0\). By the strengthened observation after M1, the internal indicators \(e_i=1\), \(i\ge2\), form at most one consecutive block: their corresponding adjacent-repeat starts lie at one time or two consecutive times. They therefore create at most one such downward transition. The initial indicator \(e_1\) can create at most one additional transition.

Thus the outputs are nondecreasing and omit at most two integers of \([y_1,y_k]\), including when \(t_1=r\) and \(e_1\) comes from the seed.

The repair requires both the complete-list convention and the left-boundary correction.

---

**4. Referee decisions for every row of L §3.**

| Row in L | Decision |
|---|---|
| Line 75: replacement of 1.1(c), pair count | **GAP:** factor two is correct; arbitrary seeds require a finite correction to the displayed condition. |
| Line 76: replacement of 1.1(d), 2.3, run bound | **GAP:** M3 needs repair, and the original run hypothesis has the wrong left boundary for direct application. The stated \(J=3P+2\) remains valid. |
| Line 77: replacement of 2.1, minimal classes | **GAP:** explicitly exclude first visits inside the seed. |
| Line 78: replacement of 1.2, renewal | **CORRECT:** a direct proof using M1 and corrected freezing is given below. |
| Line 79: replacement of 2.7(b), window inequality | **GAP:** the asserted coverage explanation is false, but the final inequality is correct. |
| Line 80: replacement of 2.8, recursion | **GAP:** the recursion follows after repairing 2.7(b); the description of \(E\) is incorrect. |

Here are the derivations and repairs.

**Row 1: pair count, L line 75.**

> “The pair count of Theorem E loses a factor 2. The numerical condition \(2\cdot(\cdot)^2+2\le N\) becomes \(4\cdot(\cdot)^2+2\le N\).”

The multiplicity factor two is correct by M2. The displayed finite condition needs a seed correction.

Write
\[
Q=\left\lfloor\frac{N+1}{H+1}\right\rfloor
 \left(\left\lfloor\frac{N+1}{D}\right\rfloor+1\right).
\]
Take \(N\) large enough that every seed value is at most \(N+1\). Generated values also satisfy this bound.

Assume both conclusions of Theorem E fail, and set
\[
s=\#\{n\le N:a(n)\le V\}<N/4,\qquad
B=\{n<N:a(n+1)>V\}.
\]
There are at least \(N-1-2s\) indices with \(n,n+1\in B\). Discard the at most \(r\) indices \(n<r\). More than
\[
N/2-1-r
\]
remain.

For each remaining index, the recurrence implies that \(a(n)\) is a multiple of a heavy divisor \(d\ge D\). The same holds for \(a(n+1)\). The candidate set for either coordinate has size at most \(Q\). Each pair occurs at most twice, so
\[
N/2-1-r<2Q^2.
\]
Therefore the following condition suffices:
\[
\boxed{4Q^2+2r+2\le N.}
\tag{E2}
\]

This is a finite seed correction. With the reference parameters, \(Q^2=O(N^{0.92})\), so (E2) holds for all sufficiently large \(N\).

**Row 2: run bound, L line 76.**

> “M3: the outputs of a run of visits to \(v\) cover \([y_1,y_k]\) except for \(\le2\) integers … So a run has length \(\le3P+2\).”

The original run hypothesis in S, lines 124–125, excludes proper-divisor visits in \((u,w]\). Corrected freezing instead needs exclusion in
\[
(t_1-2,t_k-2].
\]
These are different conditions.

**Repair preserving the stated constant.** Consider an original-style run of \(k\) visits in \([u,w]\), with \(u\ge r\), \(u>T_1\), and no proper divisor of \(v\) in \((u,w]\). Discard visits at times \(u\) and \(u+1\), if present. At most two visits are discarded.

For the remaining complete block, its first time \(t_1\) satisfies \(t_1\ge u+2\), so
\[
(t_1-2,t_k-2]\subseteq(u,w].
\]
Corrected M3 applies. Its output interval omits at most two integers. Every actual output occurs after \(T_1\), so confinement forbids it from being \(1\bmod P\).

If that interval contained at least \(3P\) integers, it would contain at least three integers congruent to \(1\bmod P\). At most two can be missing, a contradiction. Its cardinality is therefore at most \(3P-1\).

By M2, the number of remaining visits exceeds the number of distinct outputs by at most one. Thus there are at most \(3P\) remaining visits and
\[
\boxed{k\le3P+2.}
\]
This supplies the missing boundary argument.

**Row 3: minimal classes, L line 77.**

> “The first visit to a minimal class \(c\) at time \(t>T_1+2\) outputs … \(A+0\).”

The calculation requires \(t\ge r\), since successors inside the seed are prescribed rather than generated.

**Repair.** Restrict to first visits satisfying
\[
t>\max(r,T_1+2).
\]
All other first visits belong to a finite set. For the remaining visits, minimality excludes visited proper divisors other than \(1\), first occurrence gives \(\operatorname{co}_{t-2}(c)=0\), and \(t-2>T_1\) gives
\[
a(t+1)=K_{t-2}(c)=A.
\]
Distinct minimal values give distinct occurrence times of \(A\). Under NoRec, \(A\) occurs finitely often. Hence there are finitely many minimal values.

Equivalently, the proof may enlarge its finite cutoff to include the seed, while retaining \(A=\operatorname{co}_\infty(1)\).

**Row 4: renewal, L line 78.**

> “M3 for the divisor-minimal recurring value: its outputs are unbounded and miss at most 2 integers. Gives (ii).”

The conclusion is correct, and eventual exact consecutiveness gives a simpler proof.

Choose a divisor-minimal recurring value \(c\). Its finitely many proper divisors each occur finitely often. By M1, there are also only finitely many adjacent repetitions of \(c\).

Start sufficiently late that:

- all relevant delayed counter windows are after the last proper-divisor visit;
- all adjacent repetitions of \(c\) have finished;
- the recurrence applies.

For the consecutive late visits \(t_1<t_2<\cdots\), every gap is at least two. Formula (F2) has \(e_i=0\) throughout, so
\[
a(t_i+1)=a(t_1+1)+(i-1).
\]
Every integer at least \(a(t_1+1)\) occurs.

**Row 5: window inequality, L line 79.**

> “By M3 the map from \(v\)-visits to their outputs covers the \(K\)-values reached at \(v\)-visits, except for at most 2 defects and 2 boundary values …”

**This intermediate assertion is WRONG.** A general window can contain many proper-divisor visits, so the freeze hypothesis is unavailable.

A concrete counterexample is
\[
\delta=2,\quad\text{seed }(1,2,1),\quad v=8,\quad T=2,\quad N=71.
\]
Direct computation from the recurrence gives:

| Visit time \(t\) | \(K_t(8)\) | Output \(a(t+1)=K_{t-2}(8)\) |
|---:|---:|---:|
| 11 | 10 | 8 |
| 12 | 11 | 9 |
| 24 | 13 | 12 |
| 44 | 16 | 15 |
| 52 | 17 | 16 |
| 71 | 20 | 19 |

The five counter values
\[
10,11,13,17,20
\]
are reached at \(8\)-visits and are absent from the outputs of all \(8\)-visits in the window. Thus “at most four” is false.

Here \(K_T(8)=3\), \(K_N(8)=20\), and there are eleven proper-divisor visits in the window. This does **not** contradict the desired inequality, which includes \(P(v)\).

**Replacement proof of the required inequality.** Fix \(T\ge r\), and use the notation of S §2.3:
\[
\begin{aligned}
h&=\#\{t\in(T,N]:a(t)=v\},\\
P(v)&=\#\{t\in(T,N]:a(t)\mid v,\ a(t)\ne v\},\\
x(v)&=\#\{t\in(T,N]:a(t)=v,\ a(t+1)\text{ is low}\},\\
J_v&=(K_T(v),K_N(v)].
\end{aligned}
\]
Let \(Y\) be the **set of distinct outputs** at the \(h\) visits to \(v\).

By M2,
\[
|Y|\ge h-1.
\]
Every output lies between \(K_{T-1}(v)\) and \(K_N(v)\). Since
\[
K_T(v)-K_{T-1}(v)\le1,
\]
at most two distinct values of \(Y\) lie outside \(J_v\): the possible values \(K_{T-1}(v)\) and \(K_T(v)\). Therefore
\[
|Y\cap J_v|\ge h-3.
\]
Also
\[
|J_v|=h+P(v).
\]
Consequently,
\[
|J_v\setminus Y|\le P(v)+3.
\]
The number of distinct low values in \(Y\) is at most \(x(v)\). Hence
\[
\boxed{
\#\{y\in J_v:y\text{ is low}\}
\le P(v)+x(v)+3
\le P(v)+x(v)+4.
}
\tag{W2}
\]

This proves a slightly stronger inequality than the requested one. It does not use freezing or any restriction on proper-divisor events.

**Row 6: window recursion, L line 80.**

> “The recursion becomes \(h(v)\le\kappa P(v)+(E+8)+2x(v)\); \(E\) is a power of \(\log N\), so the constant is absorbed.”

The recursion follows from the repaired window inequality. The assertion about \(E\) is false: P, lines 343–345, specifies
\[
E=2^{\lfloor L/100\rfloor},\qquad L=\lfloor\log_2N\rfloor.
\]
Thus \(E\) is comparable to \(N^{1/100}\), not a power of \(\log N\).

**Derivation.** Put \(\kappa=\eta/(1-\eta)\), with \(\eta\le1/2\). If \(|J_v|<E\), then \(h(v)<E\). Otherwise the density lemma and the weaker \(+4\) version of (W2) give
\[
(1-\eta)(h(v)+P(v))\le P(v)+x(v)+4.
\]
Therefore
\[
h(v)\le\kappa P(v)+2x(v)+8.
\]
Combining the cases gives exactly
\[
\boxed{h(v)\le\kappa P(v)+(E+8)+2x(v).}
\]
The parameter verification below explicitly accommodates \(E+8\).

---

**5. Completion of Theorem L(b) after the repairs — proved.**

This also checks the steps covered by L, line 82:

> “Everything else is as in §2.”

Assume NoRec: every value occurs finitely often. Let \(A\) be the total number of occurrences of \(1\), and \(T_1\) its last occurrence time.

The repaired minimal-value argument gives finitely many minimal values greater than \(1\). Let \(P\) be the product of their prime divisors. Every visited value greater than \(1\) is divisible by a minimal visited value. Hence no term after \(T_1\) is congruent to \(1\bmod P\). This is the unchanged confinement argument.

Choose
\[
R=\max(r,T_1)+2,\qquad J=3P+2,\qquad C_0=R+2+A.
\]
For \(v>1\), write
\[
\Pi_N(v)=\sum_{\substack{d\mid v\\1<d<v}}\operatorname{co}_N(d).
\]
Visits after \(R\) split into at most \(1+A+\Pi_N(v)\) ordinary runs. The repaired run bound gives
\[
\operatorname{co}_N(v)
\le R+1+J(1+A+\Pi_N(v))
\le J(C_0+\Pi_N(v)).
\]
Induction on \(v\), using \(\tau(d)\le\tau(v)\) and
\(\Omega(d)\le\Omega(v)-1\) for proper divisors, gives
\[
\boxed{
\operatorname{co}_N(v)\le C_0(2J\tau(v))^{\Omega(v)}
\quad(v>1).
}
\tag{M}
\]
All constants are independent of \(N\).

For generated successors,
\[
a(n+1)=K_{n-2}(a(n))\le K_n(a(n)),
\]
so the same multiplicity bound implies that
\[
\Omega(a(n))<k
\quad\Longrightarrow\quad
a(n+1)\le
V_k:=A+2^kC_0(2J2^k)^k.
\tag{S1}
\]
Also, uniformly in the prefix length,
\[
\#\{n:a(n)\le V\}
\le A+VC_0(2JV)^{\lfloor\log_2V\rfloor}
\tag{S2}
\]
for integer \(V\ge2\). These follow by summing (M) over divisors and over values, respectively.

It remains to verify that the repaired Theorem F still supplies enough low-\(\Omega\) visits.

Use the reference parameters:
\[
\begin{gathered}
L=\lfloor\log_2N\rfloor,\qquad
T=2^{\lfloor4L/5\rfloor},\qquad
V=2^{\lfloor17L/20\rfloor},\\
H=2^{\lfloor21L/25\rfloor},\qquad
D=2^{\lfloor7L/10\rfloor},\qquad
\tau_m=2^{\lfloor L/200\rfloor},\\
E=2^{\lfloor L/100\rfloor},\qquad
b=2^{\lfloor L/10\rfloor},\qquad
\eta=\frac1{4(L+1)},\qquad
K=8000\lfloor\log_2L\rfloor.
\end{gathered}
\]
Take \(N\) sufficiently large to include all fixed seed exceptions.

Let
\[
X=\#\{n\in(T,N]:\Omega(a(n))<K\},\qquad
H_s=\sum_{v=2}^{N+1}\frac1v,\qquad
S=\sum_{v=2}^{N+1}\frac{h(v)}v.
\]
The repaired recursion, weighted summation, and
\[
h(1)\le X,\qquad \sum_{v\ge2}x(v)\le X+1
\]
give
\[
S\le2\bigl((E+8)H_s+2(X+1)\bigr).
\tag{WS2}
\]
For completeness, the weighted proper-divisor term is at most
\[
\kappa H_sS\le S/2,
\]
and \(2x(v)/v\le x(v)\) for \(v\ge2\), which yields (WS2).

Suppose \(X<b\). Then
\[
S=O(N^{0.1}).
\]
The number of terms at most \(V\) is bounded by
\[
T+1+X+VS=O(N^{0.95}),
\]
so alternative (I) of Theorem E fails for large \(N\). For \(2\le d<D\),
\[
\operatorname{co}_N(d)\le T+1+dS=O(N^{0.8})<H.
\]
For \(d=1\),
\[
\operatorname{co}_N(1)\le T+1+X=O(N^{0.8})<H.
\]
Thus alternative (II) also fails.

The remaining hypotheses of the repaired Theorem E hold:

- the unchanged divisor estimate gives \(\tau(a(n))\le\tau_m\);
- \(\tau_mH\le V\), since \(0.005+0.84<0.85\);
- \(4Q^2+2r+2=O(N^{0.92})+O(r)<N\).

This contradicts Theorem E. Therefore
\[
X\ge b.
\]

Finally, under NoRec, (S1) sends these at least \(b\) distinct low-\(\Omega\) times to distinct successor times whose values are at most \(V_K\). But
\[
\log V_K=O(K^2),
\]
and (S2) bounds the total number of such small terms by
\[
\exp(O(K^4))
=\exp(O((\log\log N)^4))
=N^{o(1)}.
\]
This is smaller than \(b\), which is comparable to \(N^{0.1}\), for sufficiently large \(N\). Contradiction.

Thus some value recurs infinitely often. The renewal proof above then shows that every sufficiently large integer occurs.

---

**6. Conditional Theorem L′ — GAP in the sketch; proved after specifying delayed blocks and the window correction.**

L, lines 23–24:

> “Suppose there is a constant \(B\) such that for every value \(v\) and every \(1\le h<\delta\),  
> \(\#\{t\ge r:a(t)=a(t+h)=v\}\le B\).”

L, lines 88–90:

> “Under the hypothesis, a run of visits to \(v\) has at most \((\delta-1)B\) skips in M3. The run bound holds with \(J=((\delta-1)B+1)P+(\delta-1)B\). A pair repeats at most \((\delta-1)B+1\) times. Then §3 goes through with these constants.”

Put
\[
C=(\delta-1)B.
\]
The argument works, but it needs the following specifications.

**Delayed freeze blocks.** Start after a fixed cutoff
\[
R\ge\max(r,T_1)+\delta.
\]
For consecutive visits to \(v\), split blocks whenever a proper-divisor visit lies between their **delayed reading times**. Thus a block \(t_1<\cdots<t_k\) satisfies
\[
\text{no proper divisor of \(v\) occurs in }(t_1-\delta,t_k-\delta].
\]
This is the condition needed for freezing.

Define
\[
b_i=\#\{s:t_i-\delta<s<t_i,\ a(s)=v\}.
\]
Every pair counted here starts after \(r\), and the uniform hypothesis gives
\[
\sum_i b_i\le C.
\]
Corrected freezing yields
\[
y_i=y_1+(i-1)+b_1-b_i,\qquad
y_i-y_{i-1}=1+b_{i-1}-b_i\ge0.
\]
The total number of skipped integers is at most
\[
\sum_{i=2}^k(b_{i-1}-b_i)_+\le C.
\]
The number of repeated-output occurrences is also at most \(C\): a zero increment requires \(b_i=b_{i-1}+1\), hence \(b_i\ge1\). Thus at least \(k-C\) outputs are distinct.

If the output interval had at least \((C+1)P\) integers, it would contain \(C+1\) forbidden residues, more than could be skipped. Consequently
\[
k\le(C+1)P+C-1.
\]
The advertised bound
\[
\boxed{J=(C+1)P+C}
\]
is therefore valid for these delayed blocks.

Separating blocks requires distinct proper-divisor events in disjoint counter intervals. Hence there are at most \(1+A+\Pi_N(v)\) blocks, and the multiplicity induction remains valid with fixed constants.

**Pair multiplicity.** M2 implies that repeated copies of a pair occur within distance less than \(\delta\). If there are \(m\) copies, the \(m-1\) consecutive gaps between them give distinct close pairs of visits to the same value. Therefore
\[
m-1\le C,\qquad m\le C+1.
\]
Theorem E consequently uses
\[
2(C+1)Q^2+2r+2\le N,
\]
which holds eventually with the same parameters.

**Window inequality.** For visits to \(v\) in \((T,N]\), let \(Y\) again denote the set of distinct outputs. Repeated outputs account for at most \(C\) occurrences, so
\[
|Y|\ge h(v)-C.
\]
Every output is at least \(K_{T+1-\delta}(v)\) and at most \(K_N(v)\). Since
\[
K_T(v)-K_{T+1-\delta}(v)\le\delta-1,
\]
at most \(\delta\) distinct outputs lie outside \(J_v\). Thus
\[
|J_v\setminus Y|\le P(v)+C+\delta,
\]
and
\[
\boxed{
\#\{y\in J_v:y\text{ is low}\}
\le P(v)+x(v)+C+\delta.
}
\]
The recursion becomes
\[
h(v)\le\kappa P(v)+E+2(C+\delta)+2x(v).
\]
All additional quantities are fixed constants. The weighted argument and parameter exponents used above are unchanged.

Finally, for a divisor-minimal recurring value, the hypothesis implies only finitely many pairs of visits at distances less than \(\delta\). After those pairs and all proper-divisor visits have finished, successive outputs increase by exactly one. This proves cofiniteness.

Thus **L′ is true under its stated uniform-\(B\) hypothesis after these repairs**. This argument does not establish the weaker, value-dependent polynomial-bound formulation mentioned in M, lines 111–113.

---

**7. Numerical attack and reproducibility.**

The independent program is `programs/referee/audit.py`. It generates terms using the literal formula
\[
a(n+1)=\sum_{j=0}^{n-\delta}[a(n)\bmod a(j)=0].
\]
No author implementation was used.

**Numerical results:**

| Check | Range actually run | Result |
|---|---|---|
| M1 and M2 | \(\delta=0,1,2,3,4\); \(r=\delta,\delta+1\); every seed with \(a(0)=1\) and \(a(1),\ldots,a(r)\in\{1,2,3,4\}\); generated through index 120; tested starts \(r\le t<120\) | 1,705 sequences; no violation |
| Corrected freezing | All complete visit blocks in those prefixes satisfying the freeze hypothesis, for \(\delta\le2\) | 907 blocks for \(\delta=0\), 3,667 for \(\delta=1\), 15,943 for \(\delta=2\); no violation |
| Literal M3 | Same search | Counterexample \(\delta=2\), seed \((1,1,1)\), visits \(2,3\) |
| Stronger set window bound \(|J_v\setminus Y|\le P(v)+3\) | \(\delta=2\); all 80 seeds above with \(r=2,3\); every \(r\le T<N\le80\); every \(1\le v\le\max_{0\le n\le81}a(n)\) | 6,316,245 checks; no violation |
| Required low window inequality | Same windows; “low” defined by \(\Omega(y)<K\), for each \(K=1,\ldots,6\) | 37,897,470 checks; no violation |
| Claimed coverage of \(K\)-values reached at \(v\)-visits | Same window search | Counterexample with seed \((1,2,1)\), \(v=8,T=2,N=71\), as displayed above |

The largest observed value of
\[
|J_v\setminus Y|-P(v)
\]
was \(2\). This is only a finite-range observation; the proof above establishes the sufficient bound \(3\).

Execution reports are saved as:

- `programs/referee/exhaustive.json`
- `programs/referee/windows.json`

The commands executed were:
```text
python3 audit.py exhaustive > exhaustive.json
python3 audit.py windows > windows.json
```

The programs completed with exit code 0.

No Lean process was run. The finite searches are evidence about the stated ranges, not proofs of recurrence or cofiniteness. No novelty claim is made.

**Final verdict: Theorem L(b) is proved after the stated repairs. It is not proved as written. Conditional Theorem L′ is likewise proved after the stated repairs under its uniform bound \(B\).**