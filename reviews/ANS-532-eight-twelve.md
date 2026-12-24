> **Public-export note.** This report was written by an independent AI model (OpenAI Codex), not a human; it concerns the English text of note 17 (`notes/17_eight_or_twelve_conditional.md`) and the tables of its §4. After the report only the statements about the review were changed in the note (lines 8, 9 and 24), so the line references also fit the text as first published (commit a33d30b); these changes were not reviewed. Later the status of Theorem D was updated and a part on the Lean proof was inserted before §0; from §0 on, the line numbers are now larger by 14. References to the request and to internal files are replaced by short descriptions; remarks about the computing environment are removed; the mathematics and the verdicts are unchanged. Of the programs used for the report only `programs/check_note17.py` is included.

**Confirmation review**

**Verdict: CORRECT on all four items.** Theorem D is proved from the stated inputs. The two-way disjunction “8 or 12 occurs infinitely often” remains unproved.

References below are line numbers in `17_eight_or_twelve_conditional.md`.

1. **CORRECT — Theorem D and the clarifications.** Lines 38–103 preserve the valid proof reviewed in ANS-529: the emitter structure, hand lemma, pair-counting bound, separation of the emitter counts, and final delivery-time contradiction. The uniqueness argument at lines 66–68 is also correct.

   Lines 18–21 correctly distinguish **at least five visits** from **exactly five lifetime visits**, using finiteness of 8 to justify their interchange in the relevant implication. Lines 123–124 correctly restrict (ii″) to supplying §3(c), conditional on the required separation of emitter speeds.

2. **CORRECT — Title and introduction.** The title states the conditional theorem. Lines 3–4 explicitly say that “8 or 12” is not proved; lines 154–158 retain the relevant open questions. There is no overclaim here.

3. **CORRECT — Numerical tables and their scope.** I ran `check_note17.py tables` successfully and exercised its functions for all 36 specified values of \(e\). Every published triple was reproduced:

   | Case | \(2q\) histories | (i) fails | (ii″) can fail |
   |---|---:|---:|---:|
   | A, four visits | 1 | 0 | 0 |
   | A, five visits | 10 | 2 | 1 |
   | B, \(e=11\) | 28 | 10 | 9 |
   | B, \(e=13\) | 22 | 9 | 13 |
   | B, \(e=17\) | 19 | 3 | 3 |
   | B, \(e=19\) | 7 | 1 | 4 |
   | B, each of the 36 tested \(e\ge22\) | 1 | 0 | 1 |

   Both choices \(C(p_0)=4,5\) reproduce the Case A rows. For all 36 tested values, the added-source checks also succeed: an unforced complete history survives with \(2p_0q\), for both tested constants, and with \(p_1q,p_0p_1q\). The computed lifetime counts are \(9\) for \(2q\) and \(6\) for \(p_0q\).

   Lines 107–109 correctly limit these conclusions to necessary-condition models. Lines 147–148 assign no conclusion to unfinished computations. Lines 150–152 explicitly label the constant-multiple extrapolation **unverified**.

   An independent enumeration through lengths 1–14 also reproduced §2’s unique counter profile and its two delivery assignments. This is finite numerical corroboration; the theorem has a hand proof.

4. **CORRECT — Names and novelty wording.** No private paths or internal worker identifiers were found. Lines 23–26 give explicit system provenance. Lines 159–160 restrict the historical statement to the searches reported and disclaim priority. I did not independently repeat those searches or historical performance measurements.
