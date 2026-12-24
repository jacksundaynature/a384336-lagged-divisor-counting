> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the Lean theorems `seven_or_twelve`, `seven_ten_eleven_or_thirteen`, `eight_or_twelve_or_five_visits` and `eight_or_twelve_or_prime_seven` (namespace `FactorCounting.Slow`; notes 16 and 17). The referee did not run Lean. After the report, the coordinating Claude instance, separately from the instance that wrote the files, rebuilt from scratch, against the published build, the seven files that the referee had read (2026-12-24 JST); all compiled, and the four theorems depend only on propext, Classical.choice and Quot.sound. The files `SlowEnd`, `SlowHyp`, `SlowFourth`, `SlowHist`, `SlowBase` and `SlowMain` are published as `LSlowEnd`, `LSlowHyp`, `LSlowFourth`, `LSlowHist`, `LSlowBase` and `LSlowMain` in `lean/Landing/`, with changed import lines and one changed module name in a comment, and without the closing lines that print the axioms; the line numbers also fit the published files. `Check.lean`, which restates the four theorems with the full names, prints their axioms and evaluates the first 24 terms, is not included. Line references to notes 16 and 17 are to their text at commit a33d30b. The paper proofs in the notes were not shortened after the report. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The program and the logs named in the report are not included.

**Fidelity review**

**Verdict:** Items 1–3 are **CORRECT** on static review. I found no mathematical gap or hidden hypothesis. Item 4 has a **verification GAP**: I did not independently rebuild or rerun `#print axioms`.

References below use filenames relative to the supplied files, unless identified as published files. The published repository is at commit `a33d30b89c23ec4ec4370624fc4b4a6bbbbfc8af`. All ten entries in the supplied `SHA256.txt` verified successfully.

1. **Main statements and official sequence — CORRECT**

   `SlowMain.lean:19` defines its local notation `A` as `OMA.S_oeis_a384336.a`. The four theorem declarations have no hypothesis parameters.

   | Declaration | Statement | Paper correspondence |
   |---|---|---|
   | `seven_or_twelve`, lines 50–105 | Infinitely many occurrences of 7, or infinitely many occurrences of 12 | Note 16, Theorem B |
   | `seven_ten_eleven_or_thirteen`, lines 108–141 | At least one of 7, 10, 11, 13 occurs infinitely often | Note 16, Corollary C |
   | `eight_or_twelve_or_five_visits`, lines 158–198 | 8 occurs infinitely often, or 12 does, or infinitely many distinct primes occur exactly five times | Note 17, Theorem D, expressed as a disjunction |
   | `eight_or_twelve_or_prime_seven`, lines 201–225 | 8 occurs infinitely often, or 12 does, or infinitely many positions contain a prime followed by 7 | Note 17, equivalent form at lines 13–21 |

   The examples in `Check.lean:5–18` restate precisely these propositions with the official sequence name written out. They introduce no assumptions.

   **Exactly five visits.** The expression
   ```lean
   {p : ℕ | p.Prime ∧ {i : ℕ | A i = p}.encard = 5}.Infinite
   ```
   counts all occurrence positions of each prime. Since `encard` takes values in `ℕ∞`, equality to 5 excludes both fewer visits and infinitely many visits. This is exactly the paper’s assertion, not merely “at least five visits.”

   The proof also handles this distinction correctly. At `SlowMain.lean:167–188`, the eventual upper bound of five visits, together with a prefix count of five, proves that the entire occurrence set equals that finite prefix’s occurrence set.

   **Prime followed by 7.** At lines 209–225, the proof chooses a fifth occurrence for each prime occurring exactly five times, removes the finite exceptional set of primes at most 2, and obtains an injection into the required positions. The successor formula gives \(2+5=7\).

   The 0-based indexing is consistent with the paper’s convention \(A(i)=a(i+1)\), stated in note 16:23–24. A shift of positions preserves occurrence cardinalities and infinitude.

2. **Discharge of `SlowFourth` — CORRECT**

   `SlowHyp.lean:21–29` contains exactly seven fields. `SlowBase.lean:187–212` constructs all seven; it does not assume an instance.

   | Field | How it is supplied |
   |---|---|
   | `six_le` | Numerical verification for the particular \(e\) |
   | `emits` | `emits_prime` for 7 and 13; `emits_of` with `min14` for 14 |
   | `clocked` | `clocked_prime` for 7 and 13; `clocked_of` with `min14` for 14 |
   | `four` | `primes_le_four h7` in B and C; the explicit argument at `SlowMain.lean:167–188` in D |
   | `no_eleven` | Assumed under the relevant contradiction, or derived using `no_five` |
   | `first` | The first conclusion of the supplied history lemma, transferred through `setup_k` |
   | `late` | The second conclusion of the history lemma, combined with distinct delivery sources |

   The applications are:

   | Result and branch | Construction/application | History lemma and forbidden values |
   |---|---|---|
   | B, \(e=13\) | `SlowMain.lean:75–82` | `hist13`; \(\{7,11,12,14\}\) |
   | B, \(e=14\) | `SlowMain.lean:84–90` | `hist14`; \(\{7,11,12,13\}\) |
   | C, \(e=14\) | `SlowMain.lean:115–121` | `hist14'`; \(\{7,10,11,13\}\) |
   | D, \(e=7\) | `SlowMain.lean:189–198` | `hist7`; \(\{8,11,12,13\}\) |

   For 14, `min14` at `SlowMain.lean:27–36` explicitly enumerates its divisors. The only proper divisor at least 3 is 7, whose finiteness is available in B and C.

   For D, the proof does **not** assume that 7 is finite. It derives recurrence of 7 from Theorem B and finiteness of 12 at lines 164–166. It then obtains the four-visit bound from finiteness of 8 and the assumed finiteness of the set of primes with exactly five visits. The generic `no_five` lemma consequently proves finiteness of 11 and 13.

   **No hidden hypothesis or circularity.** In `SlowFourth.lean:101–102`, the section explicitly includes `H : SlowFourth e`; thus the theorem written as `no_slow_fourth : False` at line 279 has `H` as a parameter after section elaboration. Each application above supplies that parameter through `slow_of_hist`.

   The latter constructs actual finite histories using `setup_k` (`SlowBase.lean:198–205`). Its conclusions are therefore not obtained by silently assuming that the abstract history hypotheses have a witness.

   The construction of `late` is also sound. The selected delivery \(e_1\) has \(C(q)\ge4\). If its source is the fourth emitter, the history lemma supplies another delivery with count 4, whose source is distinct from that emitter (`SlowBase.lean:206–212`). This proves the precise, weaker fact needed: **one of 3, 4, 5 delivers \(2q\) when \(q\) already has four visits**. The stronger paper conclusions about two or three late deliveries are unnecessary here.

3. **Departures from the paper — CORRECT; they support shorter proofs**

   **Omitting the large-\(e\) branches — CORRECT.**

   The Lean proof avoids classifying every possible fourth emitter.

   For B, it first treats recurrence of 11, then 13, then 14. If all three are finite, it uses the source \(p_0q\), choosing a sufficiently large prime \(p_0\) whose total visit count is either 4 or 3 (`SlowMain.lean:92–105`). The contradiction requires only the three known emitters and the upper bound of four prime visits. It does not require that these are the only emitters.

   Consequently this argument also covers the paper’s \(e\ge15\) branch. That branch is absorbed, not omitted without justification.

   For C, after excluding recurrence of 14, the proof splits according to whether any sufficiently large prime reaches four visits (`SlowMain.lean:123–141`). If one does, it fixes that prime; otherwise all sufficiently large primes have at most three visits. The corresponding \(p_0q\) history contradictions cover both cases, including the paper’s \(e\ge17\) branch.

   This also simplifies the paper’s distinction between infinitely many and only finitely many four-visit primes: one suitably large four-visit prime suffices for the first argument.

   **Extracting K3 without \(\log N\) — CORRECT.**

   `SlowFourth.lean:48–57` proves, for \(x\ne0\),
   \[
   \sum_{d\mid x,\ d<x}C_N(d)\le B
   \quad\Longrightarrow\quad
   C_N(x)\le1+G(C_N(3)+3+B),
   \]
   where
   \[
   G(m)=4m(\lfloor\log_2m\rfloor+4).
   \]

   The ingredients are unconditional:

   - `event_count` bounds prime counter events by prime outputs plus proper-divisor events.
   - `prime_outputs_uncond` bounds those outputs by \(C_{N+2}(3)+1\).
   - `C_shift` gives \(C_{N+2}(3)\le C_N(3)+2\).
   - `P_eq_sum` identifies the proper-divisor contribution.
   - `F_le_of_pi` performs prime-counting inversion.

   The bound involving \(\log N\) in the existing `inv_uncond` lemma comes from replacing the inversion argument by a bound in terms of \(N\). Applying its ingredients directly avoids that weakening. This is faithful to note 16’s K3.

   `W_le` at lines 59–79 then bounds the counts of all five values 6 through 10, including 7 and 8. Thus the common proof does not need separate forbidden-output lists for its pair-count estimate.

   **Final contradiction without proving that \(e\) delivers last — CORRECT.**

   The essential statement is `gap`, `SlowFourth.lean:257–276`: for every fixed \(K\), once \(C_N(3)\) is large,
   \[
   C_N(d)>2C_N(e)+K\qquad(d=3,4,5).
   \]

   Its derivation uses the safely shifted horizon
   \[
   L_N=\min\{C_N(3),C_N(4),C_N(5),C_N(e)-2\}.
   \]
   The delivery and pair arguments at lines 104–211 place the relevant prime occurrences before the horizon and the first \(pq\) output at a position at most \(N\). This preserves the paper’s repaired time range.

   The final argument at lines 279–320 can be stated briefly:

   Choose a large prime \(q\) delivered by \(e\) at position \(t\), so
   \[
   q=C_t(e)+b.
   \]
   Apply `gap` with \(K=2b\). Each of 3, 4, 5 has count greater than \(2q\), so each has already delivered \(2q\), at an output position before \(t\).

   But \(q\) occurs at \(t+1\), and its count there is at most four. Hence its count at every earlier position is at most three. By uniqueness of a given source’s output, none of those three sources can deliver \(2q\) when \(C(q)\ge4\). This contradicts `late`.

   Thus the paper can replace the explicit “\(e\) is last” argument with this direct contradiction. Together with the preceding case reduction and the weaker late-delivery requirement, this gives a valid shorter presentation. No novelty claim is made here.

4. **Build and axioms — verification GAP**

   I did not launch Lean.

   **Existing build evidence:** the supplied `log.txt:9–15` records a successful final build of all seven modules, with reported peak memory 6.09 GB. This is supplied evidence, not an independently reproduced build.

   I also inspected the existing `Check.out` and `SlowMain.out`. Both report the following for all four theorems:
   ```text
   [propext, Classical.choice, Quot.sound]
   ```
   All seven source files of that build byte-match the supplied files. These axiom outputs remain **existing build evidence**, not fresh `#print axioms` results from this review.

   No `sorry`, `native_decide`, or explicit axiom declaration occurs in the seven supplied Lean sources. The imported official statement file does contain a `sorry` for the full conjecture, `OMA.S_oeis_a384336.main`; I found no use of that conjecture’s proof in the reviewed argument. Importing its declaration alone does not make every theorem depend on it. The existing axiom outputs likewise report no `sorryAx`.

**Independent numerical checks.** The scratch program `review_checks.py`:

- generated 3,000 terms directly from the defining recurrence;
- reproduced the first 24 terms printed in the existing `Check.out`;
- checked 768 odd-prime, 397 \(2q\), and 440 distinct-prime-product successor instances at source indices \(0\) through \(2998\), with no violation;
- enumerated all nondecreasing bounded histories and all `Dl` witnesses for lengths \(1\) through \(14\), finding no counterexample to any of the nine lemmas in `SlowHist.lean`.

These finite computations are supplementary evidence only. The **CORRECT** verdicts above concern the mathematical statements and proof arguments examined statically; an independent Lean build remains unperformed.
