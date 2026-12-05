# Lagged divisor counting and OEIS A384336: Lean proofs, notes and computations

OEIS [A384336](https://oeis.org/A384336) is

    a(1) = 1, a(2) = 2;   for n > 2, a(n) = #{ k ≤ n − 2 : a(k) divides a(n−1) }:
    1, 2, 1, 1, 2, 4, 5, 3, 3, 4, 6, 7, 3, 5, 4, 7, 4, 8, 9, 6, …

It is a "lag 1" version of the factor-counting sequence A124056, F(n+1) = #{ j ≤ n : F(j) | F(n) }: the current
term is not counted in its own successor. The OEIS entry states that 1 appears 3 times and 2 appears twice, and
conjectures that every other number appears infinitely many times.

This folder proves in Lean that **the values of A384336 are exactly the positive integers**, and that **some value
occurs infinitely often**. The full conjecture (every m ≥ 3 infinitely often) remains open. The proofs come from a
general theorem about lagged self-reading counters (Theorem L below).

**Provenance.** Produced with Claude (an AI system made by Anthropic). The proofs, Lean code, notes and programs
were written by AI instances; the owner of this repository decided to publish them. No human referee has checked
any of it. Results marked **Lean** are machine-checked. Results marked **proof** are paper proofs only.

## Prior work

- OEIS A384336 (David James Sycamore, May 28 2025): the sequence and the conjecture, with no proof.
- The parent sequence A124056 (Leroy Quet, 2006; MathOverflow question 376929). That every positive integer
  occurs was **first proved by the-omega-institute/trureturing**: issue
  [#31349](https://github.com/the-omega-institute/trureturing/issues/31349), Lean formalisation in pull request
  [#31463](https://github.com/the-omega-institute/trureturing/pull/31463).
- Our proof of the A124056 theorem is an independent second proof. It is published, with its Lean library, at
  https://github.com/jacksundaynature/factor-counting-sequence. **The Lean code in this folder imports that library**
  (the `FactorCounting` modules). The class-map form of the argument (Theorem S, paper/08b_scope.md there) is what
  we adapt here to lag 1.
- Left to Solve (lefttosolve2/open-math-agents) has the Lean statement `oeis-a384336` and the merged reduction
  `oeis-a384336.R1` (PR #154358, by @thehalvo). R1 reduces the conjecture to two hypotheses: H1 (some value
  occurs infinitely often) and H2 (a statement on the multiplicities of odd primes). Several of our corollaries use
  lemmas proved in R1 (`successor_eq`, `prime_successor`, `four_successor`, `three_and_four_recur`, `ranked_visit`,
  `unbounded_count`). Copies of the statement file and of R1 are in `lean/OMAStatements/` and
  `lean/OMAReductions/` (Apache License 2.0, unchanged).

## Results

Status labels:
- **Lean**: proved in Lean 4 in `lean/`, no `sorry`, and `#print axioms` reports only `propext`,
  `Classical.choice`, `Quot.sound` (`lean/AxCheck.lean`). All names are in namespace `FactorCounting.Lag`.
- **proof**: a written paper proof in `notes/`. The number of independent readers is given. "0 readers" means only
  the author (an AI instance) has read it.
- **numerical**: computed by a program in `programs/`, with the range stated.
- **conjecture / open**: not proved.

In Lean the sequence is 0-indexed: `a i` is the OEIS term a(i+1) (`OMA.S_oeis_a384336.a`).

| result | where | status |
|---|---|---|
| (a) Some value of A384336 occurs infinitely often (Left to Solve step `oeis-a384336.R1.H1`) | `a384336_H1`, `lean/Landing/LA384336.lean`; single-file form `lean/single/oeis-a384336.R1.H1.lean`, submitted to Left to Solve as PR #195846 (awaiting its check) | **Lean** |
| (b) The set of values of A384336 is exactly the positive integers | `a384336_range` (uses R1's lemmas) | **Lean** |
| (b′) Every integer m ≥ 3 occurs: the visits of 3 output 3, 4, 5, … with no gaps | `a384336_ge_three`, `three_emits` (use R1's lemmas) | **Lean** |
| (b″) Every sufficiently large integer occurs, from Theorem L(ii) (of R1 only `successor_eq` is used) | `a384336_cofinite` | **Lean** |
| (c) Every m ≥ 5 occurs at least twice; 3 and 4 occur infinitely often | `a384336_twice`, `a384336_three_four_infinite` (use R1's lemmas `three_and_four_recur`, `prime_successor`, `four_successor`) | **Lean** |
| (d) Theorem L(a)(i), lag 1, seed (1, 2): for every divisor map g, some class g(c(n)) is attained for infinitely many n | `theoremL1`, `lean/Landing/LClassFinal.lean` | **Lean** |
| (d′) Theorem L(a)(ii), same setting: every sufficiently large integer occurs in c; some recurring class (in the proof, the least one) outputs every large integer | `theoremL2`, `emitter_outputs`, `lean/Landing/LCofinite.lean` | **Lean** |
| (e) Slot Lemma (06 §6.2), for the actual sequence, with the hypothesis on the targets weakened from p > B + 5 to p ≥ 5 | `slot_lemma` | **Lean** |
| Theorem L(a) for lag 1 with other seeds | `notes/03_theorem.md` §2 | proof (0 readers; the seed (1, 2) case is Lean) |
| Theorem L(b): lag δ = 2, g = id, any seed: some value recurs and every large integer occurs | `notes/03_theorem.md` §3 | proof, **not refereed** (0 readers); step 2.7(b) is the one to check first |
| Theorem L′ (δ ≥ 3, conditional on a bound on close repeats) | `notes/03_theorem.md` §4 | proof sketch (0 readers) |
| Lemmas M1–M3 for the family D_δ (gap-1 repeats, pair injectivity up to the lag, lagged freeze) | `notes/02_model.md` §3 | proof (0 readers); brute-force checked (`notes/04_selfcheck.md`) |
| Lemmas E1–E4 and Proposition E6 on emitters of A384336 | `notes/06_a384336_H2.md` §1 | proof (0 readers); E1, E2, E3(a) brute-force checked to N = 2e5 |
| Theorem E5: given H1, H2 ⟺ every m ≥ 3 occurs infinitely often ⟺ infinitely many emitters ⟺ infinitely many odd primes occur infinitely often | `notes/06_a384336_H2.md` §1 | proof (0 readers) |
| Corollary 6.2′, Theorem 6.3, Lemma 6.5, Theorem 6.6 (given H1: if some m ≥ 3 occurs only finitely often, then for every k there is a finite set S_k such that the terms with Ω ≤ k and no divisor in S_k have density zero) | `notes/06_a384336_H2.md` §6 | proof (0 readers); but the density hypothesis that 6.6 needs to reach H2 fails numerically, so 6.6 cannot be used (`notes/07_density.md` §3) |
| Low-Ω terms occur at the density of integers of the same size: for Ω ≤ 1, 2, 3 the share of terms agrees with that of random integers of the same sizes to within 0.25% relative (N = 1e8 and 1e9; 0.17% at 1e9); the mean number of visits per integer does not depend on Ω (per dyadic bin 2^4–2^23 within 3%, bins 2^12–2^21 within 0.2%). Both A124056 and A384336, N = 1e9 terms | `notes/07_density.md` §1 | numerical |
| Exact identities for both sequences: the pass identity, primes output initial segments [3, occ + 2], the rank bound | `notes/07_density.md` §2.1–2.3 | proof (0 readers); 2.1, 2.2 brute-force checked to N = 3e5 |
| Harmonic form of Theorem F, and: if one prime p has occ_N(p) ≥ N/(log N)^C, then #{n ≤ N : Ω(a(n)) < K_N} ≫ N/(log N)^C | `notes/07_density.md` §2.4 | proof (0 readers) |
| Ceiling of the Theorem E/F method: it can only give X ≲ N^{1/6} low-Ω times | `notes/07_density.md` §2.5 | proof (0 readers) |
| Pigeonhole lemma; for A384336 its anti-concentration hypothesis (AC), in fixed-bin form, implies (given H1) that every m ≥ 3 occurs infinitely often | `notes/07_density.md` §2.6 | proof (0 readers) |
| Statistics of D_δ (δ = 0..4, N ≤ 1e7) and of A384336 (N ≤ 1e9) | `notes/02_model.md` §2, `notes/06_a384336_H2.md` §1–§4, §6.9 | numerical |
| Every m ≥ 3 occurs infinitely often (the OEIS conjecture; Left to Solve `oeis-a384336`) | — | **open**; equivalent to R1's H2 given H1 (Theorem E5) |
| D_δ for δ ≥ 3: some value recurs / every large value occurs | `notes/02_model.md` §4 | **open** |
| Lower uniformity of the visit counts, (AC): on dyadic bins below the frontier, the smallest d·\|I\| visit counts have average ≥ c times the bin mean (true in the data; for A384336 at least as strong as the conjecture) | `notes/07_density.md` §2.6 | **open** |
| Theorem F at density strength: a lower bound on the number of low-Ω terms of the order of the integer density (for fixed k, or for Ω < K ~ log log N) | `notes/07_density.md` §4 | **open** |
| Hypotheses A–C on which coverage statements are provable | `notes/01_wall.md` §3 | conjecture (a classification, not a theorem) |

### The Lean statements

The definitions of the lag-1 class-map sequence (`lean/Landing/LGen.lean`): `c g 0 = 1`, `c g 1 = 2`, and for
n ≥ 1, `c g (n+1) = #{ j ≤ n − 1 : g (c g j) ∣ g (c g n) }`. A divisor map is `DivMap g : ∀ m ≥ 1, g m ∣ m`
(weaker than the class maps of Theorem S). With `A = OMA.S_oeis_a384336.a`:

    theoremL1 : ∀ g, DivMap g → ∃ s, ∀ N, ∃ n > N, g (c g n) = s
    theoremL2 (hg : DivMap g) : ∃ M, ∀ m, M ≤ m → ∃ n, c g n = m
    emitter_outputs (hg : DivMap g) : ∃ s M, (∀ N, ∃ n > N, g (c g n) = s) ∧
        ∀ m, M ≤ m → ∃ n, 1 ≤ n ∧ g (c g n) = s ∧ c g (n + 1) = m
    a384336_H1 : OMA.R_oeis_a384336_R1.H1        -- ∃ v, {i | A i = v}.Infinite
    a384336_cofinite : ∃ M, ∀ m, M ≤ m → ∃ i, A i = m
    a384336_ge_three (hm : 3 ≤ m) : ∃ i, A i = m
    a384336_range : Set.range (fun i => A i) = {m | 1 ≤ m}
    a384336_twice (hm : 5 ≤ m) : ∃ i j, i < j ∧ A i = m ∧ A j = m
    a384336_three_four_infinite : {i | A i = 3}.Infinite ∧ {i | A i = 4}.Infinite
    slot_lemma (hx : 3 ≤ x)
        (hB : #{ j ≤ N : 3 ≤ A j ∧ A j ∣ x ∧ A j ≠ x } ≤ B)
        (ht : t ≤ N) (htx : A t = x) (S : Finset ℕ) (hS : S.card = B + 1)
        (hS5 : ∀ p ∈ S, 5 ≤ p) (hSl : ∀ p ∈ S, p ≤ A (t + 1)) :
        ∃ p ∈ S, ∃ s ≤ t, A s = x ∧ A (s + 1) = p

(`hB` is written with `Finset.filter` in the file.) In words, the Slot Lemma says: let x ≥ 3 occur at time t ≤ N.
Suppose that up to time N, terms that are proper divisors ≥ 3 of x occur at most B times. Then among any B + 1
integers in [5, A(t+1)], at least one is the successor of an occurrence of x at a time ≤ t.

Theorem L is proved in Lean only for the seed (1, 2), which is the A384336 seed. The paper version in
`notes/03_theorem.md` allows any seed.

## Layout

- `notes/`: working notes, each headed by its status labels.
  - `01_wall.md`: a catalogue of stopped "landing" problems and a structural model (hypotheses).
  - `02_model.md`: the family D_δ and Lemmas M1–M3.
  - `03_theorem.md`: Theorem L.
  - `04_selfcheck.md`: the self-check.
  - `05_lean_delta1.md`: the Lean proof for δ = 1, with a table comparing it to the paper proof line by line.
  - `06_a384336_H2.md`: hypothesis H2 of R1, Theorem E5, and the Slot Lemma.
  - `07_density.md`: the density of low-Ω terms (data to 1e9 for both sequences), exact identities, the N^{1/6}
    ceiling of the Theorem E/F method, and the correction to 06 §6.6.
- `lean/`:
  - `Landing/`: the modules (LGen, LCounter, LClassA, LClassE, LClassA2, LClassF, LClassFCore, LClassFinal,
    LCofinite, LA384336).
  - `OMAStatements/`, `OMAReductions/`: copies of the Left to Solve statement and of R1.
  - `AxCheck.lean`: prints the axioms of the main theorems.
  - `single/oeis-a384336.R1.H1.lean`: the one-file proof of H1. It is the import closure, including the needed
    FactorCounting modules, merged into one file, in the Left to Solve step format. It is the file prepared for the
    submission PR #195846, except that one comment line was reworded.
  - `build.sh`: the build script.
- `programs/`: the C and Python programs behind the numerical claims. Each file begins with its usage. No binaries
  are included. Compile the C files with `cc -O2`.

## Building the Lean code

The code uses Lean v4.33.1 and the Mathlib revision pinned in factor-counting-sequence (`lean/lakefile.toml`
there).

    git clone https://github.com/jacksundaynature/factor-counting-sequence
    cd factor-counting-sequence/lean && lake exe cache get && lake build && cd -
    FC_LEAN=$PWD/factor-counting-sequence/lean ./lean/build.sh

`build.sh` compiles the modules of this folder one at a time with `lake env lean`, run inside `$FC_LEAN`. The .olean
files go to `lean/.build`. The last step runs `AxCheck.lean`, whose ten lines should each end in
`[propext, Classical.choice, Quot.sound]`.

How this was tested (2026-12-05):
- `build.sh` was run end to end in its second mode, which calls `lean` directly: `BASE_LEAN_PATH` pointed at the
  Mathlib build of the pinned revision, and `FC_OLEAN` at the FactorCounting .olean files. All modules built, and
  AxCheck printed exactly the three axioms for all ten theorems.
- The `lake env` mode (the commands above) was not run as written.
- The single file was compiled by itself, with the statement and reduction inlined, with zero errors.

## License and credits

Apache License 2.0 (`LICENSE`). See `NOTICE` for third-party material. Produced with Claude (AI-assisted); the human
owner of this repository decided to publish it.
