import Landing.LSquare

/-!
# The cubic clock bound (ANS-033A Proposition 1 / Theorem 2), finite form

0-based `A`; `C n v = #{j ≤ n : A j = v}`. Call `x` **of rank ≥ 3** (`IsR3 x`) if `x ≥ 2`, `x` is not prime and `x`
is not a product of two primes. For a horizon `N` let `Ecount N` be the number of positions `i ≤ N` with `A i = 3`
whose predecessor `A (i-1)` is **not** of rank ≥ 3 (i.e. is a prime or a product of two primes).

* `pred_three`: the predecessor `x = A (i-1)` of a 3 has, among positions `≤ i-1`, divisors only at the three
  positions of 1 and at `i-1` itself (it is fresh and no proper divisor `> 1` has occurred).
* `pred_three_pf`: if moreover `x` is not prime, every prime factor of `x` exceeds `u + 2`, `u = C (i-2) 3`.
* `cube_lb`: a rank-≥3 number all of whose prime factors are `≥ B` is `≥ B³`.
* **`cubic_bound`** (unconditional): if `τ(A j) ≤ T` for `j ≤ N` and `N ≥ 16`, then
  `2·(C N 3 − Ecount N + 2)³ ≤ N + T²`.
  (Taking the last occurrence of 3 with a rank-≥3 predecessor `x`: `x ≥ (u+3)³` and the occupancy bound gives
  `2x ≤ N + T²`; all later occurrences of 3 are counted by `Ecount N`.)

* **`Ecount_bound`** (under `h5`, 5 finite): `Ecount N ≤ π(U + V + 4) + K + C (sA ⌊√N⌋ + 1) 4` for `N ≥ 16`
  (`U = C N 3`, `V = C N 4`). Prime predecessors are first visits of primes, which under `h5` are delivered by 3 or 4;
  a fresh rank-two predecessor `rs` with large prime factors is delivered by neither 3 nor 4 (its prime factors
  exceed `u + 2`, and `V ≤ C√U`), so it is not closed, and these are counted by `nonclosed_count`; the remaining
  cases have a small clock or a small predecessor and number at most `K`.

Unlike ANS-033A, no bound "Ω(x) ≤ 3" and no bound on the maximum `M` is needed: every predecessor with at least three
prime factors already gives `x ≥ (u+3)³`.

**What remains for the asymptotic statement** `U_N ≤ (N/2)^{1/3}(1 + o(1))`: `Ecount N = o(U_N)`. From the two bounds
above this needs `π(x) = o(x)`, `V = o(U)` (Lean: `lemma3`) and `N^{1/4} = o(U_N)`; the last one is the lower bound
`U_N ≥ N^{1/(2ρ)−o(1)}` (or any exponent above 1/4), which rests on the transfer of ANS-019A and is **not** formalized.
-/

namespace FactorCounting.Adjoin

open Finset FactorCounting.Lag

local notation3 "A" => OMA.S_oeis_a384336.a

/-- Rank at least three: not 1, not prime, not a product of two primes. -/
def IsR3 (x : ℕ) : Prop := 2 ≤ x ∧ ¬ x.Prime ∧ ¬ ∃ r s, r.Prime ∧ s.Prime ∧ x = r * s

open Classical in
/-- Occurrences of 3 up to `N` whose predecessor is not of rank ≥ 3. -/
noncomputable def Ecount (N : ℕ) : ℕ := ((range (N + 1)).filter (fun i => A i = 3 ∧ ¬ IsR3 (A (i - 1)))).card

theorem three_late {i : ℕ} (h : A i = 3) : 5 ≤ i := by
  by_contra hi
  push Not at hi
  interval_cases i <;> simp_all <;> revert h <;> decide

/-- The predecessor of a 3 is fresh with no visited proper divisor `> 1`. -/
theorem pred_three {i : ℕ} (h : A i = 3) :
    ∀ j, j ≤ i - 1 → A j ∣ A (i - 1) → j = 0 ∨ j = 2 ∨ j = 3 ∨ j = i - 1 := by
  classical
  have hi := three_late h
  have hs := succ_Cs (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, h] at hs
  intro j hj hd
  by_contra hne
  push Not at hne
  have h0 : A 0 = 1 := by decide
  have h2 : A 2 = 1 := by decide
  have h3 : A 3 = 1 := by decide
  have hsub : ({0, 2, 3, i - 1, j} : Finset ℕ) ⊆ (range (i - 1 + 1)).filter (fun k => A k ∣ A (i - 1)) := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    simp only [mem_filter, mem_range]
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · exact ⟨by omega, by rw [h0]; exact one_dvd _⟩
    · exact ⟨by omega, by rw [h2]; exact one_dvd _⟩
    · exact ⟨by omega, by rw [h3]; exact one_dvd _⟩
    · exact ⟨by omega, dvd_rfl⟩
    · exact ⟨by omega, hd⟩
  have hcard := card_le_card hsub
  have h5 : ({0, 2, 3, i - 1, j} : Finset ℕ).card = 5 := by
    rw [card_insert_of_notMem (by simp; omega), card_insert_of_notMem (by simp; omega),
      card_insert_of_notMem (by simp; omega), card_pair (by omega)]
  have hcs : ((range (i - 1 + 1)).filter (fun k => A k ∣ A (i - 1))).card = Cs (i - 1) (· ∣ A (i - 1)) := rfl
  rw [h5] at hcard
  omega

/-- Every prime factor of a composite predecessor of 3 exceeds `C (i-2) 3 + 2`. -/
theorem pred_three_pf {i r : ℕ} (h : A i = 3) (hc : ¬ (A (i - 1)).Prime) (hr : r.Prime) (hd : r ∣ A (i - 1)) :
    C (i - 2) 3 + 3 ≤ r := by
  have hi := three_late h
  have hP := pred_three h
  by_contra hlt
  push Not at hlt
  rcases Nat.lt_or_ge r 3 with h2 | h3
  · have hr2 : r = 2 := by have := hr.two_le; omega
    have hA1 : A 1 = 2 := by decide
    have := hP 1 (by omega) (by rw [hA1, ← hr2]; exact hd)
    omega
  · have hsA := sA_le_of_C (show 3 ≤ r by omega) (show r - 2 ≤ C (i - 2) 3 by omega)
    have hspec := sA_spec (show 3 ≤ r by omega)
    have := hP (sA r + 1) (by omega) (by rw [hspec.2]; exact hd)
    have h0 : A 0 = 1 := by decide
    have h2' : A 2 = 1 := by decide
    have h3' : A 3 = 1 := by decide
    rcases this with h' | h' | h' | h'
    · omega
    · rw [h'] at hspec; rw [h2'] at hspec; omega
    · rw [h'] at hspec; rw [h3'] at hspec; omega
    · rw [h'] at hspec; rw [hspec.2] at hc; exact hc hr

/-- A rank-≥3 number whose prime factors are all `≥ B` is at least `B³`. -/
theorem cube_lb {x B : ℕ} (hx : IsR3 x) (hB : ∀ r, r.Prime → r ∣ x → B ≤ r) : B ^ 3 ≤ x := by
  obtain ⟨hx2, hnp, hns⟩ := hx
  have hx1 : x ≠ 1 := by omega
  set r1 := x.minFac
  have hr1 : r1.Prime := Nat.minFac_prime hx1
  obtain ⟨y, hy⟩ : r1 ∣ x := Nat.minFac_dvd x
  have hy1 : y ≠ 1 := by intro h; rw [h, mul_one] at hy; exact hnp (hy ▸ hr1)
  have hy0 : y ≠ 0 := by intro h; rw [h, mul_zero] at hy; omega
  set r2 := y.minFac
  have hr2 : r2.Prime := Nat.minFac_prime hy1
  obtain ⟨z, hz⟩ : r2 ∣ y := Nat.minFac_dvd y
  have hz1 : z ≠ 1 := by
    intro h; rw [h, mul_one] at hz; exact hns ⟨r1, r2, hr1, hr2, by rw [hy, hz]⟩
  have hz0 : z ≠ 0 := by intro h; rw [h, mul_zero] at hz; omega
  set r3 := z.minFac
  have hr3 : r3.Prime := Nat.minFac_prime hz1
  have hr3z : r3 ≤ z := Nat.minFac_le (by omega)
  have d1 : r1 ∣ x := ⟨y, hy⟩
  have d2 : r2 ∣ x := ⟨r1 * z, by rw [hy, hz]; ring⟩
  have d3 : r3 ∣ x := Dvd.dvd.trans (Nat.minFac_dvd z) ⟨r1 * r2, by rw [hy, hz]; ring⟩
  have b1 := hB r1 hr1 d1
  have b2 := hB r2 hr2 d2
  have b3 := hB r3 hr3 d3
  calc B ^ 3 = B * B * B := by ring
    _ ≤ r1 * r2 * z := Nat.mul_le_mul (Nat.mul_le_mul b1 b2) (le_trans b3 hr3z)
    _ = x := by rw [hy, hz]; ring

/-- **ANS-033A Theorem 2, finite unconditional form**: `2·(C N 3 − Ecount N + 2)³ ≤ N + T²`. -/
theorem cubic_bound (N T : ℕ) (hN : 16 ≤ N) (hT : ∀ j, j ≤ N → (A j).divisors.card ≤ T) :
    2 * (C N 3 - Ecount N + 2) ^ 3 ≤ N + T ^ 2 := by
  classical
  set S3 := (range (N + 1)).filter (fun i => A i = 3 ∧ IsR3 (A (i - 1))) with hS3
  have hsplit : S3.card + Ecount N = C N 3 := by
    unfold Ecount C
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [hS3, mem_union, mem_filter, mem_range]
      tauto
    · rw [hS3, disjoint_filter]
      intro i _ h1 h2
      exact h2.2 h1.2
  rcases S3.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty] at hsplit
    have : C N 3 - Ecount N = 0 := by omega
    rw [this]
    nlinarith
  · obtain ⟨i, hiS, himax⟩ : ∃ i, i ∈ S3 ∧ ∀ j ∈ S3, j ≤ i :=
      ⟨S3.max' hne, S3.max'_mem hne, fun j hj => S3.le_max' j hj⟩
    simp only [hS3, mem_filter, mem_range] at hiS
    obtain ⟨hiN, hi3, hR3⟩ := hiS
    have hi5 := three_late hi3
    set u := C (i - 2) 3
    -- (1) at most u + 1 elements of S3
    have hcard : S3.card ≤ u + 1 := by
      have hsub : S3 ⊆ (range (i + 1)).filter (fun j => A j = 3) := by
        intro j hj
        have hle := himax j hj
        simp only [hS3, mem_filter, mem_range] at hj
        simp only [mem_filter, mem_range]
        exact ⟨by omega, hj.2.1⟩
      have h1 := card_le_card hsub
      have hpred : A (i - 1) ≠ 3 := by
        intro h3; obtain ⟨-, hnp, -⟩ := hR3; rw [h3] at hnp; exact hnp Nat.prime_three
      have e1 := C_succ (i - 2) 3
      have e2 := C_succ (i - 1) 3
      rw [show i - 2 + 1 = i - 1 by omega, if_neg hpred] at e1
      rw [show i - 1 + 1 = i by omega, if_pos hi3] at e2
      have hC : ((range (i + 1)).filter (fun j => A j = 3)).card = C i 3 := rfl
      omega
    -- (2) the predecessor is at least (u+3)³
    have hx : (u + 3) ^ 3 ≤ A (i - 1) :=
      cube_lb hR3 (fun r hr hd => pred_three_pf hi3 hR3.2.1 hr hd)
    -- (3) occupancy
    have hocc := FactorCounting.Occupancy.occupancy_a384336 (i - 2) (by omega)
    rw [show i - 2 + 1 = i - 1 by omega] at hocc
    have hτ := hT (i - 2) (by omega)
    have hτ2 : (A (i - 2)).divisors.card ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left hτ 2
    have hmono : C N 3 - Ecount N + 2 ≤ u + 3 := by omega
    have hpow : (C N 3 - Ecount N + 2) ^ 3 ≤ (u + 3) ^ 3 := Nat.pow_le_pow_left hmono 3
    omega

/-- **Cubic count against any bound `Y` for the values**: `(C N 3 − Ecount N + 2)³ ≤ Y` whenever `A j ≤ Y` for
all `j ≤ N` (and `Y ≥ 8`). Same proof as `cubic_bound`, with `x ≤ Y` in place of the occupancy bound. -/
theorem cubic_bound_max (N Y : ℕ) (hY8 : 8 ≤ Y) (hY : ∀ j, j ≤ N → A j ≤ Y) :
    (C N 3 - Ecount N + 2) ^ 3 ≤ Y := by
  classical
  set S3 := (range (N + 1)).filter (fun i => A i = 3 ∧ IsR3 (A (i - 1))) with hS3
  have hsplit : S3.card + Ecount N = C N 3 := by
    unfold Ecount C
    rw [← card_union_of_disjoint]
    · congr 1
      ext i
      simp only [hS3, mem_union, mem_filter, mem_range]
      tauto
    · rw [hS3, disjoint_filter]
      intro i _ h1 h2
      exact h2.2 h1.2
  rcases S3.eq_empty_or_nonempty with he | hne
  · rw [he, card_empty] at hsplit
    have : C N 3 - Ecount N = 0 := by omega
    rw [this]
    omega
  · obtain ⟨i, hiS, himax⟩ : ∃ i, i ∈ S3 ∧ ∀ j ∈ S3, j ≤ i :=
      ⟨S3.max' hne, S3.max'_mem hne, fun j hj => S3.le_max' j hj⟩
    simp only [hS3, mem_filter, mem_range] at hiS
    obtain ⟨hiN, hi3, hR3⟩ := hiS
    have hi5 := three_late hi3
    set u := C (i - 2) 3
    have hcard : S3.card ≤ u + 1 := by
      have hsub : S3 ⊆ (range (i + 1)).filter (fun j => A j = 3) := by
        intro j hj
        have hle := himax j hj
        simp only [hS3, mem_filter, mem_range] at hj
        simp only [mem_filter, mem_range]
        exact ⟨by omega, hj.2.1⟩
      have h1 := card_le_card hsub
      have hpred : A (i - 1) ≠ 3 := by
        intro h3; obtain ⟨-, hnp, -⟩ := hR3; rw [h3] at hnp; exact hnp Nat.prime_three
      have e1 := C_succ (i - 2) 3
      have e2 := C_succ (i - 1) 3
      rw [show i - 2 + 1 = i - 1 by omega, if_neg hpred] at e1
      rw [show i - 1 + 1 = i by omega, if_pos hi3] at e2
      have hC : ((range (i + 1)).filter (fun j => A j = 3)).card = C i 3 := rfl
      omega
    have hx : (u + 3) ^ 3 ≤ A (i - 1) :=
      cube_lb hR3 (fun r hr hd => pred_three_pf hi3 hR3.2.1 hr hd)
    have hxY := hY (i - 1) (by omega)
    have hmono : C N 3 - Ecount N + 2 ≤ u + 3 := by omega
    have hpow : (C N 3 - Ecount N + 2) ^ 3 ≤ (u + 3) ^ 3 := Nat.pow_le_pow_left hmono 3
    omega

/-- The predecessor of a late 3 is fresh: its only occurrence up to `i - 1` is at `i - 1`. -/
theorem pred_three_fresh {i j : ℕ} (h : A i = 3) (hx : 2 ≤ A (i - 1)) (hj : j ≤ i - 1) (hA : A j = A (i - 1)) :
    j = i - 1 := by
  have hi := three_late h
  have h0 : A 0 = 1 := by decide
  have h2 : A 2 = 1 := by decide
  have h3 : A 3 = 1 := by decide
  rcases pred_three h j hj (by rw [hA]) with h' | h' | h' | h'
  · rw [h', h0] at hA; omega
  · rw [h', h2] at hA; omega
  · rw [h', h3] at hA; omega
  · exact h'

theorem pred_three_ge_two {i : ℕ} (h : A i = 3) : 2 ≤ A (i - 1) := by
  have hi := three_late h
  have hs := succ_Cs (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega, h] at hs
  by_contra hlt
  push Not at hlt
  have hpos := FactorCounting.Occupancy.A_pos (i - 1)
  have h1 : A (i - 1) = 1 := by omega
  rw [h1, Cs_congr (i - 1) (fun d => Nat.dvd_one), Cs_eq_C, C_one (by omega)] at hs
  omega

/-- Distinct 3-positions with predecessors `≠ 3` have distinct clocks `C (i-2) 3`. -/
theorem clock_inj {i i' : ℕ} (h : A i = 3) (h' : A i' = 3) (hx' : A (i' - 1) ≠ 3) (hii : i < i') :
    C (i - 2) 3 < C (i' - 2) 3 := by
  have hi := three_late h
  have hi' := three_late h'
  have e1 := C_succ (i - 2) 3
  have e2 := C_succ (i - 1) 3
  rw [show i - 2 + 1 = i - 1 by omega] at e1
  rw [show i - 1 + 1 = i by omega, if_pos h] at e2
  have hle : i ≤ i' - 2 := by
    by_contra hlt
    push Not at hlt
    have : i = i' - 1 := by omega
    rw [this] at h; exact hx' h
  have := C_mono 3 hle
  split_ifs at e1 <;> omega

section W2f

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

set_option maxHeartbeats 4000000 in
/-- **The exceptional occurrences of 3, against any bound `Y` for the values**: if `A j ≤ Y` for `j ≤ N`, then
`Ecount N ≤ π(U + V + 4) + K + C (sA ⌊√Y⌋ + 1) 4`. -/
theorem Ecount_bound_max : ∃ K, ∀ N Y, 16 ≤ N → 16 ≤ Y → (∀ j, j ≤ N → A j ≤ Y) →
    Ecount N ≤ Nat.primeCounting (C N 3 + C N 4 + 4) + K + C (sA (Nat.sqrt Y) + 1) 4 := by
  classical
  obtain ⟨P, hP⟩ := primes_le_two h5
  obtain ⟨Pn, hPn⟩ := nonclosed_count h5
  obtain ⟨V₀, hV⟩ := V_le_sqrt_U h5
  set P0 := P + Pn + 5 with hP0
  set W := V₀ + 12 with hW
  refine ⟨P0 + P0 + W + 5, fun N Y hN hY16 hY => ?_⟩
  set E := (range (N + 1)).filter (fun i => A i = 3 ∧ ¬ IsR3 (A (i - 1))) with hE
  have hEc : Ecount N = E.card := rfl
  -- split E into four parts
  set Ep := E.filter (fun i => (A (i - 1)).Prime)
  set Es := E.filter (fun i => ¬ (A (i - 1)).Prime ∧ C (i - 2) 3 < P0)
  set Ev := E.filter (fun i => ¬ (A (i - 1)).Prime ∧ ¬ C (i - 2) 3 < P0 ∧ A (i - 1) < W)
  set Em := E.filter (fun i => ¬ (A (i - 1)).Prime ∧ ¬ C (i - 2) 3 < P0 ∧ ¬ A (i - 1) < W)
  have hcover : E ⊆ Ep ∪ Es ∪ Ev ∪ Em := by
    intro i hi
    simp only [Ep, Es, Ev, Em, mem_union, mem_filter]
    tauto
  have hsum := (card_le_card hcover).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _)) _))
  have memE : ∀ i ∈ E, A i = 3 ∧ ¬ IsR3 (A (i - 1)) ∧ i ≤ N := by
    intro i hi
    simp only [hE, mem_filter, mem_range] at hi
    exact ⟨hi.2.1, hi.2.2, by omega⟩
  -- predecessors determine positions
  have hxinj : ∀ i ∈ E, ∀ i' ∈ E, A (i - 1) = A (i' - 1) → i = i' := by
    intro i hi i' hi' he
    obtain ⟨h3, -, -⟩ := memE i hi
    obtain ⟨h3', -, -⟩ := memE i' hi'
    have g := pred_three_ge_two h3
    have hi5 := three_late h3; have hi5' := three_late h3'
    rcases Nat.lt_trichotomy i i' with hl | hl | hl
    · have := pred_three_fresh h3' (by rw [← he]; exact g) (show i - 1 ≤ i' - 1 by omega) he
      omega
    · exact hl
    · have := pred_three_fresh h3 g (show i' - 1 ≤ i - 1 by omega) he.symm
      omega
  -- (1) prime predecessors
  have hEp : Ep.card ≤ Nat.primeCounting (C N 3 + C N 4 + 4) + P0 := by
    have hmaps : ∀ i ∈ Ep, A (i - 1) ∈ Nat.primesLE (C N 3 + C N 4 + 4) ∪ range P0 := by
      intro i hi
      simp only [Ep, mem_filter] at hi
      obtain ⟨hiE, hpr⟩ := hi
      obtain ⟨h3, -, hiN⟩ := memE i hiE
      have hi5 := three_late h3
      simp only [mem_union, Nat.mem_primesLE, mem_range]
      by_cases hsmall : A (i - 1) < P0
      · right; exact hsmall
      · left
        refine ⟨?_, hpr⟩
        rcases occ_prime hP hpr (by omega) (by omega) (rfl : A (i - 1) = A (i - 1)) with h' | h'
        · have hs := C_three_sA (show 3 ≤ A (i - 1) by omega)
          have := C_mono 3 (show sA (A (i - 1)) ≤ N by omega)
          omega
        · have hs := C_four_sB (show 5 ≤ A (i - 1) by omega)
          have := C_mono 4 (show sB (A (i - 1)) ≤ N by omega)
          omega
    have hinj : Set.InjOn (fun i => A (i - 1)) (Ep : Set ℕ) := by
      intro i hi i' hi' he
      simp only [Ep, coe_filter, Set.mem_ofPred_eq] at hi hi'
      exact hxinj i hi.1 i' hi'.1 he
    have := (card_le_card_of_injOn _ hmaps hinj).trans (card_union_le _ _)
    rw [Nat.primesLE_card_eq_primeCounting, card_range] at this
    exact this
  -- (2) small clock
  have hEs : Es.card ≤ P0 := by
    have hmaps : ∀ i ∈ Es, C (i - 2) 3 ∈ range P0 := by
      intro i hi; simp only [Es, mem_filter] at hi; exact mem_range.mpr hi.2.2
    have hinj : Set.InjOn (fun i => C (i - 2) 3) (Es : Set ℕ) := by
      intro i hi i' hi' he
      simp only [Es, coe_filter, Set.mem_ofPred_eq] at hi hi'
      obtain ⟨h3, -, -⟩ := memE i hi.1
      obtain ⟨h3', -, -⟩ := memE i' hi'.1
      have n3 : A (i - 1) ≠ 3 := fun h => hi.2.1 (h ▸ Nat.prime_three)
      have n3' : A (i' - 1) ≠ 3 := fun h => hi'.2.1 (h ▸ Nat.prime_three)
      simp only at he
      rcases Nat.lt_trichotomy i i' with hl | hl | hl
      · have := clock_inj h3 h3' n3' hl; omega
      · exact hl
      · have := clock_inj h3' h3 n3 hl; omega
    have := card_le_card_of_injOn _ hmaps hinj
    rwa [card_range] at this
  -- (3) small predecessor
  have hEv : Ev.card ≤ W := by
    have hmaps : ∀ i ∈ Ev, A (i - 1) ∈ range W := by
      intro i hi; simp only [Ev, mem_filter] at hi; exact mem_range.mpr hi.2.2.2
    have hinj : Set.InjOn (fun i => A (i - 1)) (Ev : Set ℕ) := by
      intro i hi i' hi' he
      simp only [Ev, coe_filter, Set.mem_ofPred_eq] at hi hi'
      exact hxinj i hi.1 i' hi'.1 he
    have := card_le_card_of_injOn _ hmaps hinj
    rwa [card_range] at this
  -- (4) the main part: non-closed rough semiprimes
  have hEm : Em.card ≤ C (sA (Nat.sqrt Y) + 1) 4 := by
    have hsemi : ∀ i ∈ Em, ∃ r s, r.Prime ∧ s.Prime ∧ r ≤ s ∧ A (i - 1) = s * r := by
      intro i hi
      simp only [Em, mem_filter] at hi
      obtain ⟨h3, hnR, -⟩ := memE i hi.1
      have g := pred_three_ge_two h3
      unfold IsR3 at hnR
      push Not at hnR
      obtain ⟨r, s, hr, hs, he⟩ := hnR g hi.2.1
      rcases le_total r s with h | h
      · exact ⟨r, s, hr, hs, h, by rw [he]; ring⟩
      · exact ⟨s, r, hs, hr, h, by rw [he]⟩
    choose! R S hRS using hsemi
    set F := Em.image (fun i => (R i, S i)) with hF
    have hFcard : F.card = Em.card := by
      rw [hF, card_image_of_injOn]
      intro i hi i' hi' he
      simp only [Prod.mk.injEq] at he
      have e1 := (hRS i hi).2.2.2
      have e2 := (hRS i' hi').2.2.2
      have hiE : i ∈ E := (mem_filter.mp hi).1
      have hiE' : i' ∈ E := (mem_filter.mp hi').1
      exact hxinj i hiE i' hiE' (by rw [e1, e2, he.1, he.2])
    have hX3 : 3 ≤ Nat.sqrt Y := by
      rw [Nat.le_sqrt]; omega
    rw [← hFcard]
    apply hPn (Nat.sqrt Y) hX3 F
    intro x hx
    rw [hF, mem_image] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    obtain ⟨hr, hs, hrs, hx⟩ := hRS i hi
    have hi' := hi
    simp only [Em, mem_filter] at hi'
    obtain ⟨hiE, hnp, hclock, hbig⟩ := hi'
    obtain ⟨h3, -, hiN⟩ := memE i hiE
    have hi5 := three_late h3
    set u := C (i - 2) 3
    have hru : u + 3 ≤ R i := pred_three_pf h3 hnp hr (by rw [hx]; exact Dvd.intro_left _ rfl)
    have hsu : u + 3 ≤ S i := pred_three_pf h3 hnp hs (by rw [hx]; exact Dvd.intro _ rfl)
    have hxle : A (i - 1) ≤ Y := hY (i - 1) (by omega)
    have hxsq : (u + 3) * (u + 3) ≤ A (i - 1) := by rw [hx]; exact Nat.mul_le_mul hsu hru
    refine ⟨hr, hs, by omega, hrs, ?_, ?_⟩
    · rw [Nat.le_sqrt]
      calc R i * R i ≤ S i * R i := Nat.mul_le_mul_right _ hrs
        _ = A (i - 1) := hx.symm
        _ ≤ Y := hxle
    · -- the first visit of x at i-1 is an extra arrival, so x is visited at least three times
      show ¬ ∃ n, ∀ m, n ≤ m → C m (S i * R i) = 2
      rintro ⟨n, hn⟩
      have hx5 : 5 ≤ A (i - 1) := by nlinarith
      have hy3 : A (i - 2) ≠ 3 := by
        intro hy
        have := three_succ_C hy
        rw [show i - 2 + 1 = i - 1 by omega] at this
        nlinarith
      have hy4 : A (i - 2) ≠ 4 := by
        intro hy
        have hs4 := four_succ_C hy
        rw [show i - 2 + 1 = i - 1 by omega] at hs4
        have hvW : V₀ ≤ C (i - 2) 4 := by omega
        have hv := hV (i - 2) hvW
        obtain ⟨w, hw⟩ : ∃ w, w = C (i - 2) 4 / 4 := ⟨_, rfl⟩
        rw [← hw, sq] at hv
        have hw2 : 2 ≤ w := by omega
        have hv4 : C (i - 2) 4 ≤ 4 * w + 3 := by omega
        have a0 : 2 * w ≤ w * w := by nlinarith
        have a1 : 4 * w + 1 ≤ u + 3 := by nlinarith
        have a2 : 9 ≤ u + 3 := by omega
        have a3 : 9 * (u + 3) ≤ (u + 3) * (u + 3) := Nat.mul_le_mul_right _ a2
        omega
      have hA := sA_spec (show 3 ≤ A (i - 1) by omega)
      have hB := sB_spec hx5
      have d1 : sA (A (i - 1)) + 1 ≠ i - 1 := by
        intro he; have := hA.1; rw [show sA (A (i - 1)) = i - 2 by omega] at this; exact hy3 this
      have d2 : sB (A (i - 1)) + 1 ≠ i - 1 := by
        intro he; have := hB.1; rw [show sB (A (i - 1)) = i - 2 by omega] at this; exact hy4 this
      obtain ⟨m, hm⟩ := three_visits (sA_ne_sB hx5) d1 d2 hA.2 hB.2 (rfl : A (i - 1) = A (i - 1))
      have hc := hn (m + n) (by omega)
      rw [← hx, C_eq_cnt] at hc
      have := cnt_mono (A (i - 1)) (show m ≤ m + n + 1 by omega)
      omega
  rw [hEc]
  omega

/-- **The exceptional occurrences of 3 (ANS-033A Proposition 1), finite form under `h5`**:
`Ecount N ≤ π(U + V + 4) + K + C (sA ⌊√N⌋ + 1) 4`, where the last term counts the non-closed rough semiprimes
through `nonclosed_count` (and is `O(N^{1/4})` by `nonclosed_count_sqrt`). -/
theorem Ecount_bound : ∃ K, ∀ N, 16 ≤ N →
    Ecount N ≤ Nat.primeCounting (C N 3 + C N 4 + 4) + K + C (sA (Nat.sqrt N) + 1) 4 := by
  obtain ⟨K, hK⟩ := Ecount_bound_max h5
  refine ⟨K, fun N hN => hK N N hN hN (fun j hj => ?_)⟩
  -- `A j ≤ N` for `j ≤ N`
  rcases Nat.lt_or_ge j 2 with h | h
  · interval_cases j
    · have : A 0 = 1 := by decide
      omega
    · have : A 1 = 2 := by decide
      omega
  · have := FactorCounting.Occupancy.A_succ_card (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega] at this
    have hc := card_filter_le (range (j - 1)) (fun i => A i ∣ A (j - 1))
    rw [card_range] at hc
    omega

end W2f

end FactorCounting.Adjoin

#print axioms FactorCounting.Adjoin.cubic_bound
#print axioms FactorCounting.Adjoin.Ecount_bound
