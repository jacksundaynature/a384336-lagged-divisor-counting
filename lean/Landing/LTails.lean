import Landing.LTransfer2

/-!
# The three rank tails hold at every horizon (note 13, 4.1, 4.2, 5.1, 6.4)

`eps N K = (2/3)^K · 4 e^{3 Sb N}` bounds the density of `{Ω > K}` in `[1, X]`, `X ≤ N` (`tail_eps`).
For the explicit cutoffs of `LParams`:
* `eps_Kc`: `eps N (Kc N) ≤ 1/34` (crossing);
* `eps_K5`: `4 · Tb N · eps N (K5 N) ≤ 1` (return lemma, 6.4);
* `eps_Kx`: `eps N (Kx N) · 2 (ell N + 1) ≤ 1/4`, and `hN N ≤ 2 (ell N + 1)` (extraction).
-/

namespace FactorCounting.Final

open Finset FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

noncomputable def eps (N K : ℕ) : ℝ := (2 / 3 : ℝ) ^ K * (4 * Real.exp (3 * Sb N))

theorem eps_nonneg (N K : ℕ) : 0 ≤ eps N K := by unfold eps; positivity

theorem tail_eps (N K X : ℕ) (hX : X ≤ N) :
    (((Icc 1 X).filter (fun v => K < v.primeFactorsList.length)).card : ℝ) ≤ eps N K * X := by
  have h := FactorCounting.Num.rankin_tail X K
  have hS := S_le_Sb hX
  have he : Real.exp (3 * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p) ≤ Real.exp (3 * Sb N) :=
    Real.exp_le_exp.mpr (by linarith)
  unfold eps
  have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
  calc _ ≤ (X : ℝ) * (2 / 3 : ℝ) ^ K * (4 * Real.exp (3 * ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p)) := h
    _ ≤ (X : ℝ) * (2 / 3 : ℝ) ^ K * (4 * Real.exp (3 * Sb N)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = (2 / 3 : ℝ) ^ K * (4 * Real.exp (3 * Sb N)) * X := by ring

theorem Tail_of_eps {N K : ℕ} {ε : ℝ} (h : eps N K ≤ ε) : Tail N K ε := by
  intro y hy
  have := tail_eps N K y hy
  have hy0 : (0 : ℝ) ≤ y := Nat.cast_nonneg _
  calc _ ≤ eps N K * y := this
    _ ≤ ε * y := mul_le_mul_of_nonneg_right h hy0

theorem Tail_mono {N N' K : ℕ} {ε : ℝ} (h : N ≤ N') (ht : Tail N' K ε) : Tail N K ε :=
  fun y hy => ht y (hy.trans h)

/-- `e^{3 Sb N} ≤ 3^{14} (ell N + 1)^{12}`. -/
theorem exp_Sb (N : ℕ) : Real.exp (3 * Sb N) ≤ 3 ^ 14 * ((ell N : ℝ) + 1) ^ 12 := by
  unfold Sb
  have hpos : (0 : ℝ) < (ell N : ℝ) + 1 := by positivity
  have e : 3 * (9 / 2 + 4 * Real.log ((ell N : ℝ) + 1)) = 27 / 2 + (12 : ℕ) * Real.log ((ell N : ℝ) + 1) := by
    push_cast; ring
  rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_log hpos]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 : Real.exp (27 / 2) ≤ Real.exp 14 := Real.exp_le_exp.mpr (by norm_num)
  have h2 : Real.exp 14 = Real.exp 1 ^ 14 := by rw [← Real.exp_nat_mul]; norm_num
  have h3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have h4 : Real.exp 1 ^ 14 ≤ 3 ^ 14 := pow_le_pow_left₀ (Real.exp_pos 1).le h3 14
  linarith

theorem ell_lt2' (N : ℕ) : (ell N : ℝ) + 1 ≤ 2 ^ (ell2 N + 1) := by
  have : ell N + 1 < 2 ^ (ell2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  exact_mod_cast this.le

/-- `(2/3)^{36 (ell2 + 1)} (ell + 1)^{12} ≤ 1`. -/
theorem main_factor (N : ℕ) : (2 / 3 : ℝ) ^ (36 * (ell2 N + 1)) * ((ell N : ℝ) + 1) ^ 12 ≤ 1 := by
  obtain ⟨n, hn⟩ : ∃ n, n = ell2 N + 1 := ⟨_, rfl⟩
  have h1 : ((ell N : ℝ) + 1) ^ 12 ≤ (2 ^ n) ^ 12 := by
    rw [hn]; exact pow_le_pow_left₀ (by positivity) (ell_lt2' N) 12
  rw [← hn]
  calc (2 / 3 : ℝ) ^ (36 * n) * ((ell N : ℝ) + 1) ^ 12 ≤ (2 / 3 : ℝ) ^ (36 * n) * (2 ^ n) ^ 12 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((16 / 27 : ℝ) ^ 12) ^ n := by
        rw [show (2 / 3 : ℝ) ^ (36 * n) = ((2 / 3) ^ 36) ^ n from pow_mul _ _ _,
          show ((2 : ℝ) ^ n) ^ 12 = (2 ^ 12) ^ n by rw [← pow_mul, ← pow_mul, mul_comm], ← mul_pow]
        norm_num
    _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)

theorem eps_Kc (N : ℕ) : eps N (Kc N) ≤ 1 / 34 := by
  unfold eps Kc
  have h1 := exp_Sb N
  have h2 := main_factor N
  rw [pow_add]
  have hA : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (36 * (ell2 N + 1)) := by positivity
  have hB : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ 64 := by positivity
  calc (2 / 3 : ℝ) ^ (36 * (ell2 N + 1)) * (2 / 3) ^ 64 * (4 * Real.exp (3 * Sb N))
      ≤ (2 / 3 : ℝ) ^ (36 * (ell2 N + 1)) * (2 / 3) ^ 64 * (4 * (3 ^ 14 * ((ell N : ℝ) + 1) ^ 12)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    _ = ((2 / 3 : ℝ) ^ (36 * (ell2 N + 1)) * ((ell N : ℝ) + 1) ^ 12) * ((2 / 3) ^ 64 * 4 * 3 ^ 14) := by ring
    _ ≤ 1 * ((2 / 3) ^ 64 * 4 * 3 ^ 14) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ 1 / 34 := by norm_num

theorem eps_K5 (N : ℕ) : 4 * (Tb N : ℝ) * eps N (K5 N) ≤ 1 := by
  unfold eps K5 Tb
  have h1 := exp_Sb N
  have h2 := main_factor N
  obtain ⟨n, hn⟩ : ∃ n, n = ell2 N + 1 := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = yN N := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = Ly N := ⟨_, rfl⟩
  rw [← hn] at h2 ⊢; rw [← hy, ← hL]
  have hl : (ell N : ℝ) + 1 ≤ 2 ^ n := by rw [hn]; exact ell_lt2' N
  -- the y-part and the L-part
  have hy' : (2 / 3 : ℝ) ^ (3 * y * n) * ((ell N : ℝ) + 1) ^ y ≤ 1 := by
    have : ((ell N : ℝ) + 1) ^ y ≤ (2 ^ n) ^ y := pow_le_pow_left₀ (by positivity) hl y
    calc (2 / 3 : ℝ) ^ (3 * y * n) * ((ell N : ℝ) + 1) ^ y ≤ (2 / 3 : ℝ) ^ (3 * y * n) * (2 ^ n) ^ y :=
          mul_le_mul_of_nonneg_left this (by positivity)
      _ = ((16 / 27 : ℝ)) ^ (y * n) := by
          rw [show (2 / 3 : ℝ) ^ (3 * y * n) = ((2 / 3) ^ 3) ^ (y * n) by rw [← pow_mul]; ring_nf,
            show ((2 : ℝ) ^ n) ^ y = 2 ^ (y * n) by rw [← pow_mul, mul_comm], ← mul_pow]
          norm_num
      _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hL' : (2 / 3 : ℝ) ^ (2 * L) * (2 : ℝ) ^ L ≤ 1 := by
    rw [pow_mul, ← mul_pow]; exact pow_le_one₀ (by positivity) (by norm_num)
  have e : (2 / 3 : ℝ) ^ (2 * L + 3 * y * n + 36 * n + 50) =
      (2 / 3 : ℝ) ^ (2 * L) * (2 / 3) ^ (3 * y * n) * (2 / 3) ^ (36 * n) * (2 / 3) ^ 50 := by
    rw [pow_add, pow_add, pow_add]
  rw [e]
  push_cast
  have hE : 4 * Real.exp (3 * Sb N) ≤ 4 * (3 ^ 14 * ((ell N : ℝ) + 1) ^ 12) := by linarith
  have hP : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (2 * L) * (2 / 3) ^ (3 * y * n) * (2 / 3) ^ (36 * n) * (2 / 3) ^ 50 := by
    positivity
  calc 4 * (((ell N : ℝ) + 1) ^ y * 2 ^ L) *
        ((2 / 3 : ℝ) ^ (2 * L) * (2 / 3) ^ (3 * y * n) * (2 / 3) ^ (36 * n) * (2 / 3) ^ 50 * (4 * Real.exp (3 * Sb N)))
      ≤ 4 * (((ell N : ℝ) + 1) ^ y * 2 ^ L) *
        ((2 / 3 : ℝ) ^ (2 * L) * (2 / 3) ^ (3 * y * n) * (2 / 3) ^ (36 * n) * (2 / 3) ^ 50 *
          (4 * (3 ^ 14 * ((ell N : ℝ) + 1) ^ 12))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_left hE hP
    _ = ((2 / 3 : ℝ) ^ (2 * L) * 2 ^ L) * ((2 / 3 : ℝ) ^ (3 * y * n) * ((ell N : ℝ) + 1) ^ y) *
          ((2 / 3 : ℝ) ^ (36 * n) * ((ell N : ℝ) + 1) ^ 12) * (16 * 3 ^ 14 * (2 / 3) ^ 50) := by ring
    _ ≤ 1 * 1 * 1 * (16 * 3 ^ 14 * (2 / 3) ^ 50) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul (mul_le_mul hL' hy' (by positivity) (by norm_num)) h2 (by positivity) (by norm_num)
    _ ≤ 1 := by norm_num

theorem hN_eq_harmonic (N : ℕ) : hN N = (harmonic (N + 1) : ℝ) := by
  induction N with
  | zero => unfold hN; simp [harmonic]
  | succ n ih =>
    unfold hN at ih ⊢
    rw [Finset.sum_Icc_succ_top (by omega), ih, harmonic_succ (n + 1)]
    push_cast; ring

theorem hN_le (N : ℕ) : hN N ≤ 2 * ((ell N : ℝ) + 1) := by
  rw [hN_eq_harmonic]
  have h := harmonic_le_one_add_log (N + 1)
  have hN2 : N + 1 ≤ 2 ^ (ell N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hlog : Real.log ((N + 1 : ℕ) : ℝ) ≤ ((ell N : ℝ) + 1) * Real.log 2 := by
    have e : Real.log ((2 : ℝ) ^ (ell N + 1)) = ((ell N + 1 : ℕ) : ℝ) * Real.log 2 := Real.log_pow _ _
    have h' : Real.log ((N + 1 : ℕ) : ℝ) ≤ Real.log ((2 : ℝ) ^ (ell N + 1)) := by
      apply Real.log_le_log (by positivity)
      exact_mod_cast (show (N + 1 : ℕ) ≤ 2 ^ (ell N + 1) from hN2)
    rw [e] at h'; push_cast at h' ⊢; exact h'
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have : ((ell N : ℝ) + 1) * Real.log 2 ≤ (ell N : ℝ) + 1 := by
    have hpos : (0 : ℝ) ≤ (ell N : ℝ) + 1 := by positivity
    nlinarith
  push_cast at h hlog ⊢
  have hl0' : (0 : ℝ) ≤ ell N := Nat.cast_nonneg _
  linarith

theorem eps_Kx (N : ℕ) : eps N (Kx N) * (2 * ((ell N : ℝ) + 1)) ≤ 1 / 4 := by
  unfold eps Kx
  have h1 := exp_Sb N
  have h2 := main_factor N
  obtain ⟨n, hn⟩ : ∃ n, n = ell2 N + 1 := ⟨_, rfl⟩
  rw [← hn] at h2 ⊢
  have hl : (ell N : ℝ) + 1 ≤ 2 ^ n := by rw [hn]; exact ell_lt2' N
  have hx : (2 / 3 : ℝ) ^ (4 * n) * ((ell N : ℝ) + 1) ≤ 1 := by
    calc (2 / 3 : ℝ) ^ (4 * n) * ((ell N : ℝ) + 1) ≤ (2 / 3 : ℝ) ^ (4 * n) * 2 ^ n :=
          mul_le_mul_of_nonneg_left hl (by positivity)
      _ = (32 / 81 : ℝ) ^ n := by rw [pow_mul, ← mul_pow]; norm_num
      _ ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have e : (2 / 3 : ℝ) ^ (40 * n + 80) = (2 / 3 : ℝ) ^ (36 * n) * (2 / 3) ^ (4 * n) * (2 / 3) ^ 80 := by
    rw [← pow_add, ← pow_add]; ring_nf
  rw [e]
  have hE : 4 * Real.exp (3 * Sb N) ≤ 4 * (3 ^ 14 * ((ell N : ℝ) + 1) ^ 12) := by linarith
  have hP : (0 : ℝ) ≤ (2 / 3 : ℝ) ^ (36 * n) * (2 / 3) ^ (4 * n) * (2 / 3) ^ 80 := by positivity
  have hl0 : (0 : ℝ) ≤ 2 * ((ell N : ℝ) + 1) := by positivity
  calc (2 / 3 : ℝ) ^ (36 * n) * (2 / 3) ^ (4 * n) * (2 / 3) ^ 80 * (4 * Real.exp (3 * Sb N)) *
        (2 * ((ell N : ℝ) + 1))
      ≤ (2 / 3 : ℝ) ^ (36 * n) * (2 / 3) ^ (4 * n) * (2 / 3) ^ 80 * (4 * (3 ^ 14 * ((ell N : ℝ) + 1) ^ 12)) *
        (2 * ((ell N : ℝ) + 1)) := by
        apply mul_le_mul_of_nonneg_right _ hl0
        exact mul_le_mul_of_nonneg_left hE hP
    _ = ((2 / 3 : ℝ) ^ (36 * n) * ((ell N : ℝ) + 1) ^ 12) * ((2 / 3 : ℝ) ^ (4 * n) * ((ell N : ℝ) + 1)) *
          (8 * 3 ^ 14 * (2 / 3) ^ 80) := by ring
    _ ≤ 1 * 1 * (8 * 3 ^ 14 * (2 / 3) ^ 80) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul h2 hx (by positivity) (by norm_num)
    _ ≤ 1 / 4 := by norm_num

end FactorCounting.Final
