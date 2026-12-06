import Mathlib

/-!
# Two elementary number-theory bounds

* `sum_inv_primes_le` : `∑_{p ≤ N} 1/p ≤ 9/2 + 4 log (⌊log₂ N⌋ + 1)` (dyadic blocks and the
  primorial bound `n# ≤ 4^n`; no Mertens).
* `rankin_tail` : `#{n ≤ X : Ω(n) > K} ≤ X (2/3)^K · 4 exp (3 ∑_{p ≤ X} 1/p)`
  (Rankin's trick with `z = 3/2` and the finite Euler product over `X`-smooth numbers).
-/

open Finset

namespace FactorCounting.Num

/-! ## Task 1 -/

/-- Primes in a dyadic block `(2^k, 2^{k+1}]`: `k · #B ≤ 2^{k+2}`. -/
lemma block_card_mul_le (k : ℕ) (B : Finset ℕ) (hB : ∀ p ∈ B, p.Prime ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1)) :
    k * B.card ≤ 2 ^ (k + 2) := by
  have h1 : (2 ^ k) ^ B.card ≤ ∏ p ∈ B, p :=
    Finset.pow_card_le_prod B id _ (fun p hp => (hB p hp).2.1.le)
  have h2 : ∏ p ∈ B, p ≤ ∏ p ∈ Nat.primesLE (2 ^ (k + 1)), p := by
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      rw [Nat.mem_primesLE]
      exact ⟨(hB p hp).2.2, (hB p hp).1⟩
    · intro p hp _
      exact (Nat.mem_primesLE.1 hp).2.one_lt.le
  have h3 : ∏ p ∈ Nat.primesLE (2 ^ (k + 1)), p ≤ 4 ^ (2 ^ (k + 1)) := by
    rw [← primorial_eq_prod_primesLE]
    exact primorial_le_four_pow _
  have h4 : (4 : ℕ) ^ (2 ^ (k + 1)) = 2 ^ (2 ^ (k + 2)) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
    congr 1
    ring
  have := h1.trans (h2.trans h3)
  rw [h4, ← pow_mul] at this
  exact (Nat.pow_le_pow_iff_right (by norm_num)).1 this

/-- A dyadic block contributes at most `4/k`. -/
lemma block_sum_le (k : ℕ) (hk : 1 ≤ k) (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime ∧ 2 ^ k < p ∧ p ≤ 2 ^ (k + 1)) :
    ∑ p ∈ B, (1 : ℝ) / p ≤ 4 / k := by
  have hc := block_card_mul_le k B hB
  have hpos : (0 : ℝ) < 2 ^ k := by positivity
  calc ∑ p ∈ B, (1 : ℝ) / p ≤ ∑ _p ∈ B, (1 : ℝ) / 2 ^ k := by
        apply Finset.sum_le_sum
        intro p hp
        apply one_div_le_one_div_of_le hpos
        exact_mod_cast (hB p hp).2.1.le
    _ = B.card / 2 ^ k := by simp [div_eq_mul_inv]
    _ ≤ 4 / k := by
        have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        rw [div_le_div_iff₀ hpos hk']
        have : ((k * B.card : ℕ) : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hc
        push_cast at this
        have e : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
        linarith

lemma sum_inv_primes_le_harmonic (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p ≤ 1 / 2 + 4 * (harmonic (Nat.log 2 N) : ℝ) := by
  set L := Nat.log 2 N
  have hmaps : ∀ p ∈ Nat.primesLE N, Nat.log 2 (p - 1) ∈ range (L + 1) := by
    intro p hp
    rw [mem_range, Nat.lt_succ_iff]
    exact Nat.log_mono_right (by have := (Nat.mem_primesLE.1 hp).1; omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.sum_range_succ']
  have h0 : ∑ p ∈ Nat.primesLE N with Nat.log 2 (p - 1) = 0, (1 : ℝ) / p ≤ 1 / 2 := by
    have hsub : (Nat.primesLE N).filter (fun p => Nat.log 2 (p - 1) = 0) ⊆ {2} := by
      intro p hp
      rw [mem_filter, Nat.mem_primesLE] at hp
      obtain ⟨⟨_, hpr⟩, hl⟩ := hp
      rw [Nat.log_eq_zero_iff] at hl
      have := hpr.two_le
      rw [mem_singleton]
      omega
    calc _ ≤ ∑ p ∈ ({2} : Finset ℕ), (1 : ℝ) / p :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = 1 / 2 := by simp
  have hk : ∀ i ∈ range L,
      ∑ p ∈ Nat.primesLE N with Nat.log 2 (p - 1) = i + 1, (1 : ℝ) / p ≤ 4 * (1 / ((i + 1 : ℕ) : ℝ)) := by
    intro i _
    rw [mul_one_div]
    apply block_sum_le (i + 1) (by omega)
    intro p hp
    rw [mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨_, hpr⟩, hl⟩ := hp
    have h2 := hpr.two_le
    have hne : p - 1 ≠ 0 := by omega
    have a := Nat.pow_log_le_self 2 hne
    have b := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (p - 1)
    rw [hl] at a b
    refine ⟨hpr, by omega, by omega⟩
  have hH : (harmonic L : ℝ) = ∑ i ∈ range L, (1 / ((i + 1 : ℕ) : ℝ)) := by
    simp [harmonic]
  rw [hH, Finset.mul_sum]
  have := Finset.sum_le_sum hk
  linarith

theorem sum_inv_primes_le (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p ≤ 9 / 2 + 4 * Real.log (Nat.log 2 N + 1) := by
  have h := sum_inv_primes_le_harmonic N
  have hH := harmonic_le_one_add_log (Nat.log 2 N)
  have hlog : Real.log (Nat.log 2 N) ≤ Real.log (Nat.log 2 N + 1) := by
    rcases Nat.eq_zero_or_pos (Nat.log 2 N) with h0 | h0
    · rw [h0]; simp
    · apply Real.log_le_log (by exact_mod_cast h0) (by linarith)
  linarith

/-! ## Task 2 -/

/-- The weight `n ↦ (3/2)^Ω(n) / n`. -/
noncomputable def wt (n : ℕ) : ℝ := (3 / 2 : ℝ) ^ n.primeFactorsList.length / n

lemma wt_nonneg (n : ℕ) : 0 ≤ wt n := by unfold wt; positivity

lemma wt_one : wt 1 = 1 := by simp [wt]

lemma wt_mul (m n : ℕ) : wt (m * n) = wt m * wt n := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [wt]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [wt]
  have := ArithmeticFunction.cardFactors_mul hm.ne' hn.ne'
  simp only [ArithmeticFunction.cardFactors_apply] at this
  simp only [wt, this, pow_add, Nat.cast_mul]
  rw [mul_div_mul_comm]

lemma wt_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) : wt (p ^ e) = ((3 / 2 : ℝ) / p) ^ e := by
  have := ArithmeticFunction.cardFactors_apply_prime_pow (k := e) hp
  rw [ArithmeticFunction.cardFactors_apply] at this
  simp [wt, this, div_pow]

lemma ratio_lt_one {p : ℕ} (hp : p.Prime) : (3 / 2 : ℝ) / p < 1 := by
  have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  rw [div_lt_one (by linarith)]
  linarith

/-- Finite Euler product: the `X`-smooth sum of the weight equals `∏_{p ≤ X} (1 - 3/(2p))⁻¹`. -/
lemma hasSum_wt_smooth (X : ℕ) :
    HasSum (fun m : (X + 1).smoothNumbers => wt m)
      (∏ p ∈ Nat.primesLE X, (1 - (3 / 2 : ℝ) / p)⁻¹) := by
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ ↦ ‖wt (p ^ n)‖) := by
    intro p hp
    simp_rw [wt_prime_pow hp, norm_pow, Real.norm_eq_abs]
    apply summable_geometric_of_lt_one (abs_nonneg _)
    rw [abs_of_nonneg (by positivity)]
    exact ratio_lt_one hp
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := wt) wt_one (fun {m n} _ => wt_mul m n) hsum (X + 1)).2
  have e : ∏ p ∈ Nat.primesLE X, (1 - (3 / 2 : ℝ) / p)⁻¹
      = ∏ p ∈ (X + 1).primesBelow, ∑' n : ℕ, wt (p ^ n) := by
    apply Finset.prod_congr rfl
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.1 hp).2
    simp_rw [wt_prime_pow hpr]
    rw [tsum_geometric_of_lt_one (by positivity) (ratio_lt_one hpr)]
  rw [e]
  exact h

lemma sum_wt_le_prod (X : ℕ) :
    ∑ n ∈ Icc 1 X, wt n ≤ ∏ p ∈ Nat.primesLE X, (1 - (3 / 2 : ℝ) / p)⁻¹ := by
  have h := sum_le_hasSum ((Icc 1 X).subtype (· ∈ (X + 1).smoothNumbers))
    (fun i _ => wt_nonneg i) (hasSum_wt_smooth X)
  rw [Finset.sum_subtype_eq_sum_filter (f := wt), Finset.filter_true_of_mem] at h
  · exact h
  intro n hn
  rw [mem_Icc] at hn
  exact Nat.mem_smoothNumbers_of_lt (by omega) (by omega)

lemma inv_one_sub_le_exp {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) : (1 - u)⁻¹ ≤ Real.exp (2 * u) := by
  have he := Real.add_one_le_exp (2 * u)
  rw [inv_le_iff_one_le_mul₀' (by linarith)]
  nlinarith

lemma factor_le {p : ℕ} (hp : p.Prime) :
    (1 - (3 / 2 : ℝ) / p)⁻¹ ≤ (if p = 2 then 4 else 1) * Real.exp (3 * (1 / p)) := by
  split_ifs with h2
  · subst h2
    norm_num
  · have h3 : (3 : ℝ) ≤ p := by
      have := hp.two_le
      have : 3 ≤ p := by omega
      exact_mod_cast this
    rw [one_mul]
    have := inv_one_sub_le_exp (u := (3 / 2 : ℝ) / p) (by positivity)
      (by rw [div_le_iff₀ (by linarith)]; linarith)
    convert this using 2
    field_simp

lemma prod_le_exp (X : ℕ) :
    ∏ p ∈ Nat.primesLE X, (1 - (3 / 2 : ℝ) / p)⁻¹
      ≤ 4 * Real.exp (3 * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p) := by
  calc ∏ p ∈ Nat.primesLE X, (1 - (3 / 2 : ℝ) / p)⁻¹
      ≤ ∏ p ∈ Nat.primesLE X, ((if p = 2 then (4 : ℝ) else 1) * Real.exp (3 * (1 / p))) := by
        apply Finset.prod_le_prod
        · intro p hp
          have hpr := (Nat.mem_primesLE.1 hp).2
          have := ratio_lt_one hpr
          have : 0 < 1 - (3 / 2 : ℝ) / p := by linarith
          positivity
        · intro p hp
          exact factor_le (Nat.mem_primesLE.1 hp).2
    _ = (∏ p ∈ Nat.primesLE X, (if p = 2 then (4 : ℝ) else 1)) *
          Real.exp (3 * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p) := by
        rw [Finset.prod_mul_distrib, Finset.mul_sum, Real.exp_sum]
    _ ≤ 4 * Real.exp (3 * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        rw [Finset.prod_ite_eq']
        split_ifs <;> norm_num

/-- Rankin's trick: `#{n ≤ X : Ω n > K} ≤ X (2/3)^K ∑_{n ≤ X} (3/2)^Ω(n)/n`. -/
lemma rankin_card_le_sum (X K : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => K < n.primeFactorsList.length)).card : ℝ)
      ≤ X * (2 / 3 : ℝ) ^ K * ∑ n ∈ Icc 1 X, wt n := by
  rw [Finset.card_eq_sum_ones, Nat.cast_sum, Nat.cast_one, Finset.mul_sum]
  calc ∑ n ∈ (Icc 1 X).filter (fun n => K < n.primeFactorsList.length), (1 : ℝ)
      ≤ ∑ n ∈ (Icc 1 X).filter (fun n => K < n.primeFactorsList.length),
          (X * (2 / 3 : ℝ) ^ K * wt n) := by
        apply Finset.sum_le_sum
        intro n hn
        rw [mem_filter, mem_Icc] at hn
        obtain ⟨⟨h1, hX⟩, hK⟩ := hn
        have hn0 : (0 : ℝ) < n := by exact_mod_cast h1
        have hnX : (n : ℝ) ≤ X := by exact_mod_cast hX
        have hz : (3 / 2 : ℝ) ^ K * (3 / 2) ≤ (3 / 2 : ℝ) ^ n.primeFactorsList.length := by
          rw [← pow_succ]
          exact pow_le_pow_right₀ (by norm_num) hK
        have hc : (2 / 3 : ℝ) ^ K * (3 / 2 : ℝ) ^ K = 1 := by
          rw [← mul_pow]; norm_num
        unfold wt
        rw [show (X : ℝ) * (2 / 3) ^ K * ((3 / 2) ^ n.primeFactorsList.length / n)
            = (X / n) * ((2 / 3) ^ K * (3 / 2) ^ n.primeFactorsList.length) by ring]
        have hXn : 1 ≤ (X : ℝ) / n := by rw [le_div_iff₀ hn0]; linarith
        have hp : 1 ≤ (2 / 3 : ℝ) ^ K * (3 / 2) ^ n.primeFactorsList.length := by
          have h23 : (0 : ℝ) ≤ (2 / 3) ^ K := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hz h23]
        nlinarith
    _ ≤ ∑ n ∈ Icc 1 X, (X * (2 / 3 : ℝ) ^ K * wt n) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
        intro i _ _
        have := wt_nonneg i
        positivity

theorem rankin_tail (X K : ℕ) :
    (((Finset.Icc 1 X).filter (fun n => K < n.primeFactorsList.length)).card : ℝ)
      ≤ X * (2 / 3 : ℝ) ^ K * (4 * Real.exp (3 * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p)) := by
  refine (rankin_card_le_sum X K).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (sum_wt_le_prod X).trans (prod_le_exp X)

end FactorCounting.Num
