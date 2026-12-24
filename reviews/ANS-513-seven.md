> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the first version of the paper proof that at least one of 7, 10 and 12 occurs infinitely often in A384336 (note 16 §2). Line references refer to unpublished first versions; the published text is `notes/16_seven_disjunctions.md`. Note 16 gives the proof in the form of the Lean proof, which treats the cases e = 13 and e = 14 differently. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs named in the report are not included.

**PROVED.** At least one of \(7,10,12\) occurs infinitely often in A384336. The submitted argument is correct. Below I supply the temporal cutoff details and expand the essential delivery-count argument for \(e=13\).

The independent computations reproduce zero admissible \(2q\) histories in every requested branch and zero formula violations through \(10^6\) terms. No Lean compilation was performed.

## 1. Referee verdicts

Line numbers refer to the first version of the proof.

| Lines | Claim | Verdict |
|---|---|---|
| 16 | Sufficiently large primes have at most four visits under “\(7\) finite” | **CORRECT.** Their fifth visit outputs \(7\). |
| 16 | \(3,4,5\) are emitters | **CORRECT**, using their established recurrence and the finite occurrences of \(1,2\). |
| 16 | At most one of \(11,13,14\) recurs; any recurring one is the fourth emitter | **CORRECT.** For \(14\), finiteness of \(7\) is essential. Five emitters would force five visits to every sufficiently large prime. |
| 17 | \(y_j=4+c_j+j\), with \(0\le c_j\le4\) nondecreasing | **CORRECT.** Here \(c_j\) is evaluated separately at each visit, not frozen over the history. |
| 17 | At the \(k\)-th emitter delivery, \(c_j\ge k\) | **CORRECT**, once \(q\) exceeds all emitter startup thresholds. |
| 17 | \(y_1\le9\), and successive outputs increase by at most \(5\) | **CORRECT.** |
| 18 | Case with \(11,13,14\) all finite | **CORRECT.** |
| 20 | \(e=11\) contradiction | **CORRECT.** The required jump forces a forbidden output \(10\). |
| 21 | \(e=13\): sole candidate \((5,6,8,9,13)\), followed necessarily by forbidden \(14\) | **CORRECT.** The candidate accommodates at most **two** emitter deliveries, so it cannot already contain all four. |
| 22 | \(e=14\) contradiction | **CORRECT.** Reaching \(14\) forces an earlier output \(7\). |

There is no substantive mathematical gap. The qualifications and expansions below make the short proof complete.

## 2. Complete proof

Use one-based indexing:
\[
a(1)=1,\qquad a(2)=2,\qquad
a(t+1)=\#\{s<t:a(s)\mid a(t)\}\quad(t\ge2).
\]
This is the definition of [OEIS A384336](https://oeis.org/A384336).

Write
\[
C_t(x)=\#\{s\le t:a(s)=x\},\qquad
\mu(x)=\lim_{t\to\infty}C_t(x).
\]
The initial segment and induction give
\[
C_t(1)=3,\qquad C_t(2)=2\qquad(t\ge5).
\]

Assume, for contradiction, that \(7,10,12\) all occur finitely often.

**Emitters and sufficiently large primes.** An emitter is a recurring value with no recurring proper divisor. At consecutive visits \(u<v\) to a fixed value \(x\),
\[
a(v+1)-a(u+1)
=1+\#\{u<s<v:a(s)\text{ is a proper divisor of }x\}.
\]
Thus, after all proper-divisor visits have ended, an emitter outputs consecutive increasing integers. It delivers every sufficiently large integer exactly once.

The established recurrence of \(3,4,5\) therefore makes them emitters.

At its \(r\)-th visit, an odd prime outputs \(r+2\). Consequently, only finitely many primes can have five visits: each such prime supplies a distinct occurrence of \(7\). Hence
\[
\mu(q)\le4
\]
for all sufficiently large primes \(q\). There can be at most four emitters, since five emitters would each deliver every sufficiently large prime.

If \(11\) or \(13\) recurs, it is an emitter. If \(14\) recurs, it is an emitter because its proper divisors \(1,2,7\) are all finite. Therefore at most one of \(11,13,14\) recurs. If one does, it is the unique fourth emitter.

**Cutoff convention.** In each case below, choose a time after the last occurrence of every fixed value declared forbidden in that case. Then choose \(q\) sufficiently large that:

- \(\mu(q)\le4\);
- \(q\) and \(2q\) have not appeared before that time;
- every relevant emitter delivers \(q\) and \(2q\) in its consecutive-output tail.

This uses only finitely many cutoffs. It does not assume that the entire sequence eventually lies in the union of emitter multiples.

**The \(2q\) formula and delivery constraint.** Let \(t_j\) be the \(j\)-th visit to \(2q\), and put
\[
c_j=C_{t_j}(q),\qquad y_j=a(t_j+1).
\]
The divisors of \(2q\) are \(1,2,q,2q\), so
\[
\boxed{y_j=3+2+c_j+(j-1)=4+c_j+j.}
\]
Moreover,
\[
0\le c_1\le c_2\le\cdots\le4,
\]
and therefore
\[
y_1\le9,\qquad
1\le y_{j+1}-y_j=1+c_{j+1}-c_j\le5.
\]

Order the emitter deliveries of \(2q\) chronologically. Before an emitter delivers \(2q\), that same emitter has already delivered \(q\), because its tail outputs increase consecutively and \(q<2q\). Thus, if the \(k\)-th emitter delivery occurs at visit \(j\),
\[
j\ge k,\qquad c_j\ge k.
\]
In particular, the third delivery outputs at least \(10\), and the fourth outputs at least \(12\).

**Case A: \(11,13,14\) are all finite.** All outputs \(10,\ldots,14\) are forbidden. The third emitter delivery ensures that some output is at least \(10\). Since \(y_1\le9\), the first such output must jump from at most \(9\) to at least \(15\). This requires an increment of at least \(6\), contradicting the increment bound \(5\).

**Case B: the fourth emitter is \(11\).** Among \(10,\ldots,14\), only \(11\) is allowed. The fourth delivery outputs at least \(12\), so it must output at least \(15\).

The first crossing to at least \(15\) must therefore follow an output \(y_j=11\); a crossing directly from at most \(9\) is impossible. Its increment is at least \(4\), giving
\[
c_{j+1}-c_j\ge3,\qquad c_j\le1.
\]
Since \(11=4+j+c_j\), we have \(j\ge6\). Monotonicity gives \(c_3\le1\). But
\[
y_3=7+c_3\ne7,
\]
so \(c_3=1\), and consequently \(c_5=1\). Hence
\[
y_5=4+5+1=10,
\]
a contradiction.

**Case C: the fourth emitter is \(13\).** Among \(10,\ldots,14\), only \(13\) is allowed. Because the fourth delivery outputs at least \(12\), the history must reach \(13\): it cannot jump directly from at most \(9\) to at least \(15\).

Suppose \(y_j=13\). Its predecessor is at most \(9\), so
\[
c_j-c_{j-1}\ge3.
\]
Together with \(j+c_j=9\) and \(c_j\le4\), this leaves \(j=5\) or \(6\).

If \(j=6\), then \(c_6=3\) and \(c_5=0\), forcing \(c_3=0\) and \(y_3=7\), impossible.

If \(j=5\), then \(c_5=4\) and \(c_4\le1\). Avoiding \(7\) at visits \(2\) and \(3\) forces
\[
(c_1,c_2,c_3,c_4,c_5)=(0,0,1,1,4).
\]
Thus the sole prefix reaching \(13\) is
\[
(y_1,\ldots,y_5)=(5,6,8,9,13).
\]
Any sixth visit would have \(c_6=4\) and output \(14\), forbidden.

This prefix cannot contain four emitter deliveries. Visits \(1,2\), with counter \(0\), cannot be emitter deliveries. Visits \(3,4\), with counter \(1\), accommodate at most one delivery in total. Visit \(5\) accommodates at most one further delivery. Thus at most two deliveries fit, contradicting the required four.

**Case D: the fourth emitter is \(14\).** Among \(10,\ldots,14\), only \(14\) is allowed. The third delivery ensures that the history reaches at least \(10\). At the first crossing, the increment bound forces
\[
y_{j-1}=9,\qquad y_j=14.
\]
The increment \(5\) requires
\[
c_{j-1}=0,\qquad c_j=4.
\]
The equation \(9=4+(j-1)\) gives \(j-1=5\). Hence \(c_3=0\), so \(y_3=7\), again impossible.

All cases contradict the assumption. Therefore
\[
\boxed{\mu(7)=\infty\quad\text{or}\quad
       \mu(10)=\infty\quad\text{or}\quad
       \mu(12)=\infty.}
\]

## 3. Independent numerical reproduction

**NUMERICAL.** I wrote `check_histories.py` and `check_sequence.cpp`. The validators were implemented before I read the submitted Python programs. Results are retained in `histories_results.json` and `sequence_results.txt`.

### Local histories

For emitter set \(E\), the history validator imposes precisely these necessary conditions:
\[
0\le c_1\le\cdots\le c_\ell\le4,\qquad
y_j=4+j+c_j\in S_E\setminus\{10,12\},
\]
where \(S_E=\bigcup_{e\in E}e\mathbb N\), together with distinct indices
\[
j_1<\cdots<j_{|E|},\qquad c_{j_k}\ge k.
\]
It does **not** require the final prime counter to have reached its lifetime total.

Two traversals agreed: recursive history generation with greedy delivery matching, and direct enumeration of nondecreasing counter lists with all possible delivery counts retained.

| Branch | Admissible histories |
|---|---:|
| \(E=\{3,4,5\}\) | 0 |
| \(E=\{3,4,5,11\}\) | 0 |
| \(E=\{3,4,5,13\}\) | 0 |
| \(E=\{3,4,5,14\}\) | 0 |
| Every other admissible \(e\le60\) | 0 |
| All admissible \(e>60\) | 0 |

The 21 admissible fourth emitters through \(60\) are
\[
11,13,14,17,19,22,23,26,29,31,34,37,38,41,43,46,47,49,53,58,59.
\]
Including the three-emitter branch and a large-\(e\) representative, there were 23 executed branches. Direct enumeration examined 6,187 counter lists of lengths \(1,\ldots,12\) per branch: **142,301 lists in total**, with zero accepted.

**PROVED completeness of the finite search.** Among
\[
7,11,13,14,17,19,
\]
at most one belongs to \(S_E\). Thus at least five are forbidden. A history can skip at most four levels, because its total available increase in \(c_j\) is at most four, including increases before its first visit. Therefore no output reaches \(19\), even without forbidding \(10,12\). This also proves that all \(e>60\) have identical relevant behavior.

With \(10,12\) additionally forbidden, the fifth forbidden level is at most \(14\), so every output is below \(14\) and every history has length at most \(9\). The length-\(12\) enumeration is exhaustive.

As controls, the program reproduced the twelve ANS-065 profile counts:
\[
17,57,147,285,225,223,239,178,75,65,62,62,
\]
and the two stated \(F_6\) histories
\[
(5,8,9,10,12),\qquad(8,9,10).
\]

### First \(10^6\) terms

The C++ program generates the sequence directly from
\[
a(t+1)=\sum_{d\mid a(t)}C_t(d)-1.
\]
A literal earlier-position implementation independently matched its first 2,000 terms.

| Check | Result |
|---|---:|
| Terms generated | 1,000,000 |
| Maximum term | 63,231 |
| Final term | 11,572 |
| \(2q\) formula checks, all odd primes \(q\) | 79,556 |
| Formula violations | **0** |
| Checks restricted to \(q\ge7\) | 75,070 |
| Distinct such primes \(q\ge7\) | 1,838 |

The submitted selection of eight primes was reproduced exactly:

| Primes \(q\) | Counters at recorded \(2q\) visits | Outputs |
|---|---|---|
| \(10357,13397,15787\) | \((3,3,3)\) | \((8,9,10)\) |
| \(12043\) | \((1,3,4)\) | \((6,9,11)\) |
| \(14561\) | \((1,3,3)\) | \((6,9,10)\) |
| \(15649,15991,17863\) | \((1,1,1)\) | \((6,7,8)\) |

All eight output lists meet \(\{7,10,11,12,13,14\}\).

Here “counter at most four” concerns the recorded \(2q\) visits. It does not assert a lifetime cap in the actual sequence.

## 4. Relation to published work

I inspected the published repository checkout at commit
`fc5eb7948667e90243c4ff61e2956bda9e77d55a`, searching its README, notes, review reports and Lean sources.

**The three-way disjunction was not found as an existing stated result.** Its ingredients are already published:

- `notes/15_seven_status.md:24–40`: the prime cap, emitter branches and finite forbidden values;
- `reviews/ANS-051-seven.md`, §5.1: the scalar history model and compulsory-delivery constraints;
- `reviews/ANS-065-seven.md`, §4.2: the exact \(2p\) successor formula and same-stream delivery order.

Thus this is a short additional consequence of the existing local machinery.

It is **not subsumed by** the previously stated results “\(5\) or \(12\) recurs,” “\(5\) recurs,” or “\(6\) recurs.” In particular,
`Adjoin.five_or_twelve` (`LAdjoin.lean:1258`) supplies no recurrence information about \(12\) once the already-proved recurrence of \(5\) satisfies its other alternative. Likewise, infinitely many recurring values need not meet a prescribed finite set.

Limited external searches on **2026-12-24 JST** covered OEIS, arXiv, trureturing and Left to Solve pull requests, using `A384336`, `"oeis-a384336"` and combinations with `"7"`, `"10"`, `"12"` and `"infinitely"`. They did not establish an earlier occurrence of this exact statement. **No global priority claim is made.**

Direct web access to the published repository failed, so the repository comparison is pinned to the local checkout above.
