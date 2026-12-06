import Mathlib

/-!
# Two elementary number-theory lemmas

* `card_divisors_le_split`: for `1 ≤ y`, `1 ≤ n`,
  `τ(n) ≤ (log₂ n + 1)^y · 2^(log_{y+1} n)`
  (split the prime factors of `n` at `y`).
* `le_of_primeCounting_le`: if `π(y) ≤ m` with `1 ≤ m`, then
  `y ≤ 4 · m · (log₂ m + 4)` (inverting Chebyshev's lower bound `Chebyshev.pi_ge`).
-/

namespace FactorCounting.Num

open Finset

/-! ## Task 1 -/

lemma factorization_le_log2 {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime) :
    n.factorization p ≤ Nat.log 2 n := by
  apply Nat.le_log_of_pow_le (by norm_num)
  calc 2 ^ n.factorization p ≤ p ^ n.factorization p :=
        Nat.pow_le_pow_left hp.two_le _
    _ ≤ n := Nat.ordProj_le p hn

lemma small_part (n y : ℕ) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors with p ≤ y, (n.factorization p + 1) ≤ (Nat.log 2 n + 1) ^ y := by
  calc ∏ p ∈ n.primeFactors with p ≤ y, (n.factorization p + 1)
      ≤ (Nat.log 2 n + 1) ^ (n.primeFactors.filter (· ≤ y)).card := by
        apply Finset.prod_le_pow_card
        intro p hp
        simp only [Finset.mem_filter] at hp
        have := factorization_le_log2 hn (Nat.prime_of_mem_primeFactors hp.1)
        omega
    _ ≤ (Nat.log 2 n + 1) ^ y := by
        apply pow_le_pow_right₀ (by omega)
        have hsub : n.primeFactors.filter (· ≤ y) ⊆ Finset.Icc 1 y := by
          intro p hp
          simp only [Finset.mem_filter] at hp
          have := (Nat.prime_of_mem_primeFactors hp.1).two_le
          simp only [Finset.mem_Icc]; omega
        simpa using Finset.card_le_card hsub

lemma large_part (n y : ℕ) (hy : 1 ≤ y) (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors with ¬ p ≤ y, (n.factorization p + 1) ≤ 2 ^ Nat.log (y + 1) n := by
  set S := n.primeFactors.filter (fun p => ¬ p ≤ y) with hS
  have h1 : ∏ p ∈ S, (n.factorization p + 1) ≤ 2 ^ (∑ p ∈ S, n.factorization p) := by
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_le_prod'
    intro p _
    exact Nat.lt_two_pow_self
  have h2 : ∑ p ∈ S, n.factorization p ≤ Nat.log (y + 1) n := by
    apply Nat.le_log_of_pow_le (by omega)
    rw [← Finset.prod_pow_eq_pow_sum]
    calc ∏ p ∈ S, (y + 1) ^ n.factorization p ≤ ∏ p ∈ S, p ^ n.factorization p := by
          apply Finset.prod_le_prod'
          intro p hp
          rw [hS, Finset.mem_filter] at hp
          exact Nat.pow_le_pow_left (by omega) _
      _ ≤ ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
          apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
          intro p hp _
          exact Nat.one_le_pow _ _ (Nat.prime_of_mem_primeFactors hp).pos
      _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm
  calc _ ≤ _ := h1
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) h2

theorem card_divisors_le_split (n y : ℕ) (hy : 1 ≤ y) (hn : 1 ≤ n) :
    n.divisors.card ≤ (Nat.log 2 n + 1) ^ y * 2 ^ (Nat.log (y + 1) n) := by
  have hn0 : n ≠ 0 := by omega
  rw [Nat.card_divisors hn0, ← Finset.prod_filter_mul_prod_filter_not n.primeFactors (· ≤ y)]
  exact Nat.mul_le_mul (small_part n y hn0) (large_part n y hy hn0)

/-! ## Task 2 -/

/-- Real-analytic step: `π(y) ≤ m` forces `y ≤ (m + 1) (log₂(y+1) + 1)`. -/
lemma le_of_pi_le_aux (y m : ℕ) (h : Nat.primeCounting y ≤ m) :
    y ≤ (m + 1) * (Nat.log 2 (y + 1) + 1) := by
  rcases Nat.lt_or_ge y 2 with hy | hy
  · have : 1 ≤ (m + 1) * (Nat.log 2 (y + 1) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    omega
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (y + 1) := ⟨_, rfl⟩
  rw [← hL]
  have hpow : y + 1 < 2 ^ (L + 1) := hL ▸ Nat.lt_pow_succ_log_self (by norm_num) _
  have hpi := Chebyshev.pi_ge y
  have hy' : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hlogy : 0 < Real.log y := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [div_le_iff₀ hlogy] at hpi
  have hm : (Nat.primeCounting y : ℝ) ≤ m := by exact_mod_cast h
  have hle1 : Real.log y ≤ Real.log (y + 1) := Real.log_le_log (by linarith) (by linarith)
  have hle2 : Real.log ((y : ℝ) + 1) ≤ (L + 1) * Real.log 2 := by
    have he : ((L : ℝ) + 1) * Real.log 2 = Real.log ((2 : ℝ) ^ (L + 1)) := by
      rw [Real.log_pow]; push_cast; ring
    rw [he]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hpow.le
  have hkey : (y : ℝ) * Real.log 2 ≤ ((m + 1) * (L + 1) : ℝ) * Real.log 2 := by
    have hpim : (Nat.primeCounting y : ℝ) * Real.log y ≤ m * Real.log y :=
      mul_le_mul_of_nonneg_right hm hlogy.le
    have hmn : (0 : ℝ) ≤ m := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hle1 hmn, mul_le_mul_of_nonneg_left hle2 hmn]
  have := le_of_mul_le_mul_right hkey hlog2
  exact_mod_cast this

lemma two_pow_ge (j : ℕ) (hj : 4 ≤ j) : 2 * j + 4 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ k hk ih => rw [pow_succ]; omega

/-- Arithmetic step: `y ≤ 2m(L+1)` with `2^L ≤ y+1` and `m < 2^(k+1)` gives `L + 1 ≤ 2k + 8`. -/
lemma log_bound (L k : ℕ) (hL : 2 ^ L ≤ 2 ^ (k + 2) * (L + 1) + 1) : L + 1 ≤ 2 * k + 8 := by
  by_contra hc
  obtain ⟨j, rfl⟩ : ∃ j, L = k + 2 + j := ⟨L - (k + 2), by omega⟩
  have hj := two_pow_ge j (by omega)
  have hP : 4 ≤ 2 ^ (k + 2) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [pow_add] at hL
  have : 2 ^ (k + 2) * (k + 2 + j + 2) ≤ 2 ^ (k + 2) * 2 ^ j :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

theorem le_of_primeCounting_le (y m : ℕ) (hm : 1 ≤ m) (h : Nat.primeCounting y ≤ m) :
    y ≤ 4 * m * (Nat.log 2 m + 4) := by
  have h1 := le_of_pi_le_aux y m h
  obtain ⟨L, hL⟩ : ∃ L, L = Nat.log 2 (y + 1) := ⟨_, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k, k = Nat.log 2 m := ⟨_, rfl⟩
  rw [← hL] at h1
  rw [← hk]
  have hy2 : 2 ^ L ≤ y + 1 := hL ▸ Nat.pow_log_le_self 2 (by omega)
  have hm2 : m < 2 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : y ≤ 2 * m * (L + 1) := by
    calc y ≤ (m + 1) * (L + 1) := h1
      _ ≤ 2 * m * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have h3 : 2 ^ L ≤ 2 ^ (k + 2) * (L + 1) + 1 := by
    have : 2 * m ≤ 2 ^ (k + 2) := by rw [pow_succ]; omega
    calc 2 ^ L ≤ y + 1 := hy2
      _ ≤ 2 * m * (L + 1) + 1 := by omega
      _ ≤ 2 ^ (k + 2) * (L + 1) + 1 := by
        have := Nat.mul_le_mul_right (L + 1) this; omega
  have h4 := log_bound L k h3
  calc y ≤ 2 * m * (L + 1) := h2
    _ ≤ 2 * m * (2 * k + 8) := Nat.mul_le_mul_left _ h4
    _ = 4 * m * (k + 4) := by ring

end FactorCounting.Num
