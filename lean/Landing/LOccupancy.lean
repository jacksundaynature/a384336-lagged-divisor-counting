import Landing.LDyadic

/-!
# The divisor-set occupancy bound (ANS-025A, Theorem 1) and the window identity (ANS-025B, Theorem 6)

**Run lemma** (`run_count`). In any 0/1 word of length `n + 1`, if `c` letters are 1 and `i` adjacent pairs are
`11`, then `2c ≤ n + 2 + i` (the number of runs of 1s is `c − i` and at most `(n + 1) − c + 1`).

**Occupancy bound.** Let `y = z t`. Count the positions of a window whose values divide `y`; adjacent pairs of such
positions are distinct ordered pairs of divisors of `y`, so there are at most `τ(y)²` of them. Hence:

* `occupancy_a384336` (A384336, 0-based `A i = a(i+1)`): for `i ≥ 1`, `2·A(i+1) ≤ i + 1 + τ(A i)²`.
  In the 1-based indexing of ANS-025A (`t = i + 1 ≥ 2`) this is exactly `2a(t+1) ≤ t + τ(a(t))²`, (18).
* `max_a384336`: if `τ(A i) ≤ T` for `1 ≤ i ≤ N` (and `N ≥ 2`), then `2·A t ≤ N + 1 + T²` for all `t ≤ N + 1`;
  1-based with `N' = N + 1` terms: `M_{N'} ≤ (N' + T²)/2`, (19).
* `occupancy_parent` (A124056, Lean's `F`, `F 0 = a(1)`): `2·F(n+1) ≤ n + 2 + τ(F n)²`; 1-based
  `2a(t+1) ≤ t + 1 + τ(a(t))²` for `t ≥ 1`. (The `+1` is needed: `1, 1, 2` gives equality at `t = 2`.)
* `max_parent`: if `τ(F i) ≤ T` for `i ≤ N`, then `2·F t ≤ N + 2 + T²` for all `1 ≤ t ≤ N + 1`.

**Window identity** (`window_a384336`): for `1 ≤ u < v` with `A u = A v`,
`A(v+1) = A(u+1) + 1 + #{u < s < v : A s ∣ A v}`. For consecutive visits of `y = A v ≥ 3` after the initial terms
(where the values 1, 2 no longer occur) the counted events are exactly the visits of proper divisors `≥ 3` of `y`,
so this is ANS-025B (10).
-/

namespace FactorCounting.Occupancy

open Finset

/-- Auxiliary form of the run lemma, keeping track of the last letter. -/
theorem run_aux (P : ℕ → Prop) [DecidablePred P] (s n : ℕ) :
    2 * (∑ j ∈ range (n + 1), if P (s + j) then 1 else 0) + (if P (s + n) then 0 else 1) ≤
      n + 2 + ∑ j ∈ range n, if P (s + j) ∧ P (s + j + 1) then 1 else 0 := by
  induction n with
  | zero => simp only [zero_add, range_one, sum_singleton, add_zero, range_zero, sum_empty]; split_ifs <;> omega
  | succ n ih =>
    have ec := sum_range_succ (fun j => if P (s + j) then 1 else 0) (n + 1)
    have ei := sum_range_succ (fun j => if P (s + j) ∧ P (s + j + 1) then 1 else 0) n
    have e : s + (n + 1) = s + n + 1 := by ring
    simp only [e] at ec ei ⊢
    rw [ec, ei]
    by_cases h1 : P (s + n) <;> by_cases h2 : P (s + n + 1) <;> simp only [h1, h2, if_true, if_false,
      and_self, and_true, and_false] at ih ⊢ <;> omega

/-- **Run lemma.** `2·#{j ≤ n : P(s+j)} ≤ n + 2 + #{j < n : P(s+j) ∧ P(s+j+1)}`. -/
theorem run_count (P : ℕ → Prop) [DecidablePred P] (s n : ℕ) :
    2 * ((range (n + 1)).filter (fun j => P (s + j))).card ≤
      n + 2 + ((range n).filter (fun j => P (s + j) ∧ P (s + j + 1))).card := by
  have h := run_aux P s n
  rw [card_filter, card_filter]
  have : 0 ≤ (if P (s + n) then 0 else 1) := Nat.zero_le _
  omega

/-- Adjacent pairs inside the divisor set of `y` are at most `τ(y)²`, given pair injectivity from `s` on. -/
theorem pairs_le (z : ℕ → ℕ) (y s n : ℕ) (hy : y ≠ 0)
    (hinj : ∀ a b, s ≤ a → s ≤ b → z a = z b → z (a + 1) = z (b + 1) → a = b) :
    ((range n).filter (fun j => z (s + j) ∣ y ∧ z (s + j + 1) ∣ y)).card ≤ y.divisors.card ^ 2 := by
  classical
  have hmaps : ∀ j ∈ (range n).filter (fun j => z (s + j) ∣ y ∧ z (s + j + 1) ∣ y),
      (z (s + j), z (s + j + 1)) ∈ y.divisors ×ˢ y.divisors := by
    intro j hj
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hj
    rw [mem_product, Nat.mem_divisors, Nat.mem_divisors]
    exact ⟨⟨h1, hy⟩, ⟨h2, hy⟩⟩
  have hinj' : Set.InjOn (fun j => (z (s + j), z (s + j + 1)))
      ((range n).filter (fun j => z (s + j) ∣ y ∧ z (s + j + 1) ∣ y) : Set ℕ) := by
    intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    have := hinj (s + a) (s + b) (by omega) (by omega) hab.1 hab.2
    omega
  calc _ ≤ (y.divisors ×ˢ y.divisors).card := card_le_card_of_injOn _ hmaps hinj'
    _ = y.divisors.card ^ 2 := by rw [card_product, sq]

/-- The abstract occupancy bound on a window `[s, s + n]`. -/
theorem occupancy_abstract (z : ℕ → ℕ) (y s n : ℕ) (hy : y ≠ 0)
    (hinj : ∀ a b, s ≤ a → s ≤ b → z a = z b → z (a + 1) = z (b + 1) → a = b) :
    2 * ((range (n + 1)).filter (fun j => z (s + j) ∣ y)).card ≤ n + 2 + y.divisors.card ^ 2 := by
  classical
  have h1 := run_count (fun k => z k ∣ y) s n
  have h2 := pairs_le z y s n hy hinj
  omega

/-! ## A384336 -/

local notation3 "A" => OMA.S_oeis_a384336.a

theorem A_pos (t : ℕ) : 1 ≤ A t := by
  rw [FactorCounting.Lag.a_eq_c_at]; exact FactorCounting.Lag.c_pos rfl t

/-- `A (i+1) = #{j < i : A j ∣ A i}` for `i ≥ 1`. -/
theorem A_succ_card (i : ℕ) (hi : 1 ≤ i) :
    A (i + 1) = ((range i).filter (fun j => A j ∣ A i)).card := by
  rw [OMA.R_oeis_a384336_R1.successor_eq i (by omega), ← List.countP_eq_length_filter, List.countP_map]
  rw [show ((fun v => decide (v ∣ A i)) ∘ A) = (fun j => decide (A j ∣ A i)) from rfl,
    FactorCounting.countP_range_eq (fun j => A j ∣ A i) i]

theorem A_pair_inj (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (h1 : A a = A b) (h2 : A (a + 1) = A (b + 1)) : a = b :=
  FactorCounting.Lag.term_pair_injOn (g := id)
    (show a ∈ {n : ℕ | 1 ≤ n} from ha) (show b ∈ {n : ℕ | 1 ≤ n} from hb)
    (by simp only [Prod.mk.injEq]; rw [← FactorCounting.Lag.a_eq_c_at, ← FactorCounting.Lag.a_eq_c_at,
      ← FactorCounting.Lag.a_eq_c_at, ← FactorCounting.Lag.a_eq_c_at]; exact ⟨h1, h2⟩)

/-- **ANS-025A, Theorem 1, for A384336** (0-based): `2·A(i+1) ≤ i + 1 + τ(A i)²` for `i ≥ 1`. -/
theorem occupancy_a384336 (i : ℕ) (hi : 1 ≤ i) : 2 * A (i + 1) ≤ i + 1 + (A i).divisors.card ^ 2 := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hy : A (n + 1) ≠ 0 := by have := A_pos (n + 1); omega
  have h0 : A 0 = 1 := by decide
  -- shift the counted window from positions `0..n` to positions `1..n+1`
  have hshift : ((range (n + 1)).filter (fun j => A j ∣ A (n + 1))).card =
      ((range (n + 1)).filter (fun j => A (1 + j) ∣ A (n + 1))).card := by
    rw [card_filter, card_filter]
    have e1 := sum_range_succ (fun j => if A j ∣ A (n + 1) then 1 else 0) (n + 1)
    have e2 := sum_range_succ' (fun j => if A j ∣ A (n + 1) then 1 else 0) (n + 1)
    simp only [h0, one_dvd, if_true, dvd_refl] at e1 e2
    have e3 : ∑ j ∈ range (n + 1), (if A (1 + j) ∣ A (n + 1) then 1 else 0) =
        ∑ j ∈ range (n + 1), (if A (j + 1) ∣ A (n + 1) then 1 else 0) := by
      apply sum_congr rfl; intro j _; rw [add_comm]
    omega
  have hocc := occupancy_abstract (fun t => A t) (A (n + 1)) 1 n hy
    (fun a b ha hb h1 h2 => A_pair_inj a b ha hb h1 h2)
  rw [A_succ_card (n + 1) hi, hshift]
  simpa using hocc

/-- **ANS-025A (19), for A384336** (0-based): with `T` bounding `τ(A i)` for `1 ≤ i ≤ N`, every term up to
position `N + 1` satisfies `2·A t ≤ N + 1 + T²`. -/
theorem max_a384336 (N T : ℕ) (hN : 2 ≤ N) (hT : ∀ i, 1 ≤ i → i ≤ N → (A i).divisors.card ≤ T) :
    ∀ t ≤ N + 1, 2 * A t ≤ N + 1 + T ^ 2 := by
  intro t ht
  have hT2 : 2 ≤ T := by
    have := hT 1 le_rfl (by omega)
    have h1 : A 1 = 2 := by decide
    rw [h1] at this
    have : (2 : ℕ).divisors.card = 2 := by decide
    omega
  have hTT : 4 ≤ T ^ 2 := by nlinarith
  rcases Nat.lt_or_ge t 2 with h | h
  · interval_cases t
    · have : A 0 = 1 := by decide
      omega
    · have : A 1 = 2 := by decide
      omega
  · obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
    have h1 := occupancy_a384336 i (by omega)
    have h2 : (A i).divisors.card ^ 2 ≤ T ^ 2 := Nat.pow_le_pow_left (hT i (by omega) (by omega)) 2
    omega

/-- **ANS-025B (10), window identity, for A384336** (0-based): for `1 ≤ u < v` with `A u = A v`,
`A(v+1) = A(u+1) + 1 + #{u < s < v : A s ∣ A v}`. -/
theorem window_a384336 (u v : ℕ) (hu : 1 ≤ u) (huv : u < v) (h : A u = A v) :
    A (v + 1) = A (u + 1) + 1 + ((Ico (u + 1) v).filter (fun s => A s ∣ A v)).card := by
  classical
  rw [A_succ_card v (by omega), A_succ_card u hu, h, card_filter, card_filter, card_filter]
  rw [← sum_range_add_sum_Ico _ (show u ≤ v by omega), sum_eq_sum_Ico_succ_bot huv]
  rw [show (if A u ∣ A v then 1 else 0) = 1 by rw [h]; simp]
  ring

/-! ## The parent sequence A124056 -/

/-- **ANS-025A Theorem 1, analogue for A124056** (Lean's `F`, 0-based): `2·F(n+1) ≤ n + 2 + τ(F n)²`. -/
theorem occupancy_parent (n : ℕ) : 2 * FactorCounting.F (n + 1) ≤ n + 2 + (FactorCounting.F n).divisors.card ^ 2 := by
  classical
  have hy : FactorCounting.F n ≠ 0 := (FactorCounting.F_pos n).ne'
  have hocc := occupancy_abstract FactorCounting.F (FactorCounting.F n) 0 n hy
    (fun a b _ _ h1 h2 => FactorCounting.Parent.pair_inj h1 h2)
  rw [FactorCounting.F_succ]
  unfold FactorCounting.D
  simpa using hocc

/-- Maximum form for A124056: with `T` bounding `τ(F i)` for `i ≤ N`, `2·F t ≤ N + 2 + T²` for `1 ≤ t ≤ N + 1`. -/
theorem max_parent (N T : ℕ) (hT : ∀ i ≤ N, (FactorCounting.F i).divisors.card ≤ T) :
    ∀ t, 1 ≤ t → t ≤ N + 1 → 2 * FactorCounting.F t ≤ N + 2 + T ^ 2 := by
  intro t h1 ht
  obtain ⟨i, rfl⟩ : ∃ i, t = i + 1 := ⟨t - 1, by omega⟩
  have := occupancy_parent i
  have h2 := Nat.pow_le_pow_left (hT i (by omega)) 2
  omega

end FactorCounting.Occupancy

#print axioms FactorCounting.Occupancy.occupancy_a384336
#print axioms FactorCounting.Occupancy.max_a384336
#print axioms FactorCounting.Occupancy.window_a384336
#print axioms FactorCounting.Occupancy.occupancy_parent
#print axioms FactorCounting.Occupancy.max_parent
