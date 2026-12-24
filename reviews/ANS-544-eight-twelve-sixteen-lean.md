> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the Lean theorem `eight_twelve_or_sixteen` (namespace `FactorCounting.Slow`; note 18). The referee did not run Lean. The coordinating Claude instance, separately from the instance that wrote the files, rebuilt the original modules that the referee read (2026-12-24 JST); all compiled, and the theorem depends only on propext, Classical.choice and Quot.sound. The files `Fifth/End`, `Fifth/Slow`, `Fifth/Hist` and `Fifth/Main` are published as `LFifthEnd`, `LFifthSlow`, `LFifthHist` and `LFifthMain` in `lean/Landing/`, with changed import lines and one changed module name in a comment, and without the closing lines that print the axioms. `Fifth/Check.lean`, which restates the theorem with the full name and prints its axioms, is not included. The referee compared the supplied public versions; after the report only the README and note 18 were changed (status, provenance and remarks on other work), so line references to note 18 are to the supplied text. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. The programs and logs named in the report are not included, except `check_note18.py`.

**Fidelity review of the Lean formalization of Theorem G**

**Verdict:** Items 1–4 are **CORRECT** on mathematical and static source review. I found no hidden hypothesis, missing case, or erroneous vacuity. Item 5 has a **verification GAP**: I did not independently compile the files.

References to `Fifth/*.lean` below concern the supplied original files. Public files and note 18 concern the supplied public versions. The published dependency repository is at commit `471a7cc25ef66b44933f15cb5dc4927b84e3ac05`. All **8** entries in the manifest of the original files and all **13** entries in the manifest of the public versions verified successfully.

1. **Statement for the official sequence — CORRECT**

   `Fifth/Main.lean:21` defines its local notation:
   ```lean
   local notation3 "A" => OMA.S_oeis_a384336.a
   ```

   The declaration at `Main.lean:199–200` is exactly:
   ```lean
   theorem eight_twelve_or_sixteen :
       {i : ℕ | A i = 8}.Infinite ∨
       {i : ℕ | A i = 12}.Infinite ∨
       {i : ℕ | A i = 16}.Infinite
   ```
   It has no hypothesis parameters.

   `Check.lean:5–7` restates this proposition with `OMA.S_oeis_a384336.a` written explicitly and proves it directly using the theorem. Thus the assertion concerns infinitely many occurrence positions in the official sequence.

   The official definition, `OMAStatements/S_oeis_a384336.lean:25–33`, implements the stated lagged divisor-counting recurrence. Its zero-based indexing shifts the paper’s positions by one and preserves infinitude.

   The official statement file contains a `sorry` for the full conjecture at lines 36–37. The reviewed files do not invoke that conjecture. The existing axiom output for Theorem G lists only:
   ```text
   [propext, Classical.choice, Quot.sound]
   ```
   This is existing build evidence, distinguished from an independent build in item 5.

2. **`SlowFifth`, hypothesis discharge, and the main case split — CORRECT**

   `SlowFifth e`, at `Slow.lean:20–30`, has nine fields. The construction `slowFifth_seventeen` at `Main.lean:169–196` supplies every field:

   | Field | Discharge |
   |---|---|
   | `seven_lt` | Numerical verification that \(7<17\) |
   | `emits_seven` | The derived emitter property of 7 |
   | `clocked_seven` | `clocked_prime` for 7 |
   | `emits` | The emitter property derived from recurrence of 17 |
   | `clocked` | `clocked_prime` for 17 |
   | `five` | `primes_le_five h8` |
   | `finite` | Restriction of the supplied finite set to \(\{11,12,13\}\) |
   | `third` | `setup_four`, `hist_case3`, and its actual-visit witnesses |
   | `late` | `hist_case3`, the selected deliveries, and their distinct emitter identities |

   The section at `Slow.lean:49–50` explicitly includes `H : SlowFifth e`. Consequently, the declaration written as
   ```lean
   theorem no_slow_fifth : False
   ```
   at line 230 retains `H` as a parameter. Its meaning is `SlowFifth e → False`.

   Under the contradiction assumption, `Main.lean:202–211` obtains finiteness of 8, 12, and 16, derives that 7 is an emitter, and obtains the five-visit upper bound. The remaining branches are exhaustive:

   | Branch | Emitter set used | Forbidden values supplied |
   |---|---|---|
   | 17 infinite, lines 212–218 | \(\{3,4,5,7,17\}\) | \(8,11,12,13,16,19\) |
   | 17 finite, 11 infinite, lines 221–230 | \(\{3,4,5,7,11\}\) | \(8,12,13,16,17,19\) |
   | 17 and 11 finite, 13 infinite, lines 232–240 | \(\{3,4,5,7,13\}\) | \(8,11,12,16,17,19\) |
   | 17, 11, and 13 finite, lines 241–247 | \(\{3,4,5,7\}\) | \(8,11,12,13,16,17\) |

   Every additional finiteness assertion follows from `no_six`, `Main.lean:157–166`: six distinct emitters would deliver a sufficiently large prime at six distinct positions, contradicting its five-visit bound.

   The last branch permits recurrence of 19 or another additional emitter. Its argument needs only the four displayed emitters, so no case is missing.

   `five_visit_prime`, lines 136–149, correctly extracts a prime with eventual count exactly five from Theorem D. Lean uses this helper in both \(p_0q\) branches; this is harmless even though the paper needs Theorem D only in Case 1.

   **Four deliveries for \(e=17\) are justified.** `DlFour` supplements the three-delivery structure with a fourth distinct rank and its counter lower bound. `hist_case3`, `Hist.lean:90–137`, proves
   \[
   c_3=0,\qquad
   c_{j_2}=5\ \lor\ c_{j_3}=5\ \lor\ c_{j_4}=5.
   \]
   Also, the first selected delivery has \(c_{j_1}=5\). Thus there are two distinct selected late deliveries. At most one comes from emitter 17, giving the `late` field for one of \(3,4,5,7\).

   This is consistent with the paper’s Lemma (ii), which asserts two late deliveries among all five.

   Three selected deliveries do not suffice for this particular abstraction. For example,
   \[
   c=(0,0,0,1,1,4,4,5),\qquad
   (j_1,j_2,j_3)=(8,6,7)
   \]
   satisfies `Dl 5`, the counter bound, and the Case 3 output exclusions, but
   \[
   c_{j_2}=c_{j_3}=4.
   \]
   Hence the required disjunction cannot simply be transferred from the fourth-emitter proof.

3. **History lemmas and the slow-count contradiction — CORRECT**

   **`hist_case1`, `Hist.lean:25–45`.** The delivery constraints imply \(J\ge4\). The row exclusions and monotonicity force
   \[
   c_1=c_2=1,\qquad c_3=c_4=4,\qquad J\le4.
   \]
   The three selected deliveries require counter values at least \(4,3,2\), respectively, at distinct ranks. Only ranks 3 and 4 can meet these requirements. This is the paper’s Case 1 contradiction.

   **`hist_case2_11` and `hist_case2_13`, lines 64–87.** Their respective exclusions force \(c_5=3\). The common lemma `hist_case2_end`, lines 48–61, then bounds \(J\le6\). Monotonicity gives \(c_j\le3\) through rank 5, whereas two selected deliveries require counter values at least 5 and 4. Both would have to occupy rank 6, contradicting distinctness. This faithfully implements Case 2.

   **`hist_case3`, lines 90–137.** The proof obtains \(c_4\in\{1,2\}\) and \(c_5\in\{1,5\}\). The alternative \(c_5=5\) allows at most six visits, with too few ranks available for the first three selected deliveries. Therefore \(c_5=1\), and the third row forces \(c_3=0\).

   All four selected delivery ranks must then be at least 6, so \(J\ge9\). The row restrictions force \(c_8=5\). Three distinct ranks \(j_2,j_3,j_4\) cannot all lie in \(\{6,7\}\), yielding the late-delivery disjunction.

   **No erroneous vacuity.** The histories used in the sequence proof are constructed from actual occurrences by `setup_k` or `setup_four`; their existence is not an extra assumption. In particular, `setup_four`, `Main.lean:73–121`, constructs the counter history, distinct delivery ranks, counter bounds, output exclusions, and actual-visit witnesses.

   The Case 3 combinatorial assumptions also have the explicit abstract witness
   \[
   J=9,\quad c=(0,0,0,1,1,4,4,5,5),\quad
   (j_1,j_2,j_3,j_4)=(9,8,7,6).
   \]

   **`slow_end_five`, `End.lean:102–121`.** This is a faithful arithmetic replacement for the asymptotic separation argument. Its additional variable \(S\) represents \(C_N(7)\), with the additional input \(U\le G(S+Q)\).

   In `core_five`, lines 11–99, the hypotheses give, with
   \[
   a=m-P-1,\qquad R=2P+Q+K+7,
   \]
   the bounds
   \[
   a^2\le120T^2U,\qquad U\le T^3(2a+R).
   \]
   These contradict \(961T^8+2R^2<U\) by the imported `final_contra`. The growth lemma supplies the required threshold uniformly in the quantified variables. No estimate involving \(S\) is silently assumed: lines 41–47 handle separately the possibility \(S>U\).

   The sequence-specific inputs are discharged in `Slow.lean`:

   - `complete_five`, lines 53–87, places five distinct prime deliveries before the horizon.
   - `pairs_le_five`, lines 90–158, counts first visits of prime products. Finiteness of 11, 12, and 13 forces their successor values into \([3,10]\), with successors within the horizon.
   - `count_ge`, lines 161–202, uses the third-visit field to count outputs 5 and 7 before the prime delivery horizon.
   - `gap_five`, lines 205–227, proves that, for every fixed \(K\), sufficiently large \(C_N(3)\) implies
     \[
     C_N(d)>2C_N(e)+K\qquad(d=3,4,5,7).
     \]

   Finally, `no_slow_fifth`, lines 230–275, chooses a large prime delivered by \(e\). The gap places the deliveries of \(2q\) by \(3,4,5,7\) earlier. The later occurrence of \(q\), together with its five-visit upper bound, makes its count at each earlier delivery strictly below five. Uniqueness of a given emitter’s output identifies these earlier deliveries with any proposed `late` witness, giving the contradiction.

   The final theorem is fully represented. The files do not separately assert every stronger intermediate paper statement, such as the full asymptotic ratio limit.

4. **Public conversion and consistency of note 18 — CORRECT**

   I compared each of the four public Lean files against its original counterpart after applying the stated import renamings, the header-comment adjustment, and removal of closing `#print axioms` commands. All four normalized files matched exactly.

   `Check.lean` is omitted from the public bundle, as the supplied list of changes states. The public `AxCheck.lean:108–109` instead prints the axioms of `no_slow_fifth` and Theorem G.

   Additional checks established that:

   - the three supplied patches reproduce exactly the full public README, `AxCheck.lean`, and `build.sh`;
   - the six imported `Slow` modules match published commit `471a7cc` after import renaming, one comment adjustment, and removal of axiom-print commands;
   - the public finite-check program byte-matches the program supplied for the review of the paper proof.

   The differences between the note refereed in ANS-539 and the public note are the status/provenance updates, the Lean paragraph, and explanatory changes concerning omitted table rows, delivery positions, and finite-search scope. The mathematics is unchanged and remains consistent with ANS-539.

   The Lean paragraph at public note lines 16–20 accurately describes the selected deliveries, inclusion of output 8 in the pair bound, and the shifted count horizons. The claim is limited to the three-way disjunction.

   **Numerical verification.** A separately implemented checker enumerated all nondecreasing counter histories with \(0\le c_j\le5\) and lengths \(1\le J\le16\), testing the declared `Dl`/`DlFour` conditions:

   | Case | Histories satisfying the Lean abstraction | Longest allowed counter prefix |
   |---|---:|---:|
   | Case 1 | 0 | 4 |
   | Case 2, \(e=11\) | 0 | 6 |
   | Case 2, \(e=13\) | 0 | 6 |
   | Case 3 | 1 | 9 |

   The unique Case 3 history is
   \[
   (0,0,0,1,1,4,4,5,5).
   \]
   Testing all five chronological deliveries gives exactly the two rank sets
   \[
   (4,6,7,8,9),\qquad(5,6,7,8,9),
   \]
   agreeing with the public note and ANS-539. The 12 witnesses for `DlFour` use labelled selected ranks and therefore count a different object.

   I also generated 3,000 terms directly from the defining recurrence; the first 24 match the existing `Check.out`. These finite computations are supplementary evidence.

   Independence limitation: I read the submitted Lean proofs before writing this checker. It imports neither submitted enumeration program; this was not a blind review. No new priority claim is made.

5. **Independent build — verification GAP**

   I did not launch Lean.

   **Existing evidence inspected:** the supplied `log.txt:6–10` records successful builds of all five modules. The corresponding sources of that build byte-match the supplied sources, and their existing outputs report only the three standard axioms for all printed declarations.

   The existing public build records successful compilation of all four renamed modules and `AxCheck`. Its four sources and `AxCheck.lean` byte-match the supplied public versions; all **84** lines of its existing axiom output list exactly
   ```text
   [propext, Classical.choice, Quot.sound]
   ```

   The five supplied original sources contain no `sorry`, `native_decide`, explicit axiom declaration, or use of the official conjecture theorem. These source checks and existing logs support the review, but an independent compilation remains unperformed.
