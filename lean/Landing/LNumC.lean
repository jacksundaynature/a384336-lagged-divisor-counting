import Mathlib

/-!
# Zeta tail and a Dirichlet-series bound by induction

* `zeta_tail`: for `s > 1`, `∑_{2 ≤ n ≤ X} n^{-s} ≤ 2^{-s} (1 + 2/(s-1))`.
* `dirichlet_induction`: if `0 ≤ f n ≤ a + κ ∑_{d ∣ n, d < n} f d` for `1 ≤ n ≤ X`,
  `∑_{2 ≤ n ≤ Y} n^{-s} ≤ ζ₁` for all `Y`, and `κ ζ₁ < 1`, then
  `∑_{1 ≤ n ≤ X} f n n^{-s} ≤ a (1 + ζ₁) / (1 - κ ζ₁)`.
-/

namespace FactorCounting.Num

/-- One step: `x^{-s} ≤ ((x-1)^{1-s} - x^{1-s})/(s-1)` for `x > 1`, `s > 1`. -/
lemma zeta_step (s x : ℝ) (hs : 1 < s) (hx : 1 < x) :
    (s - 1) * x ^ (-s) ≤ (x - 1) ^ (1 - s) - x ^ (1 - s) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.log x - Real.log (x - 1) := ⟨_, rfl⟩
  have h1 : (x - 1) ^ (1 - s) = x ^ (1 - s) * Real.exp ((s - 1) * L) := by
    rw [Real.rpow_def_of_pos hx1, Real.rpow_def_of_pos hx0, ← Real.exp_add, hLdef]
    congr 1; ring
  have h2 : x ^ (1 - s) = x * x ^ (-s) := by
    rw [sub_eq_add_neg, Real.rpow_add hx0, Real.rpow_one]
  have hL : 1 / x ≤ L := by
    have := Real.one_sub_inv_le_log_of_pos (show 0 < x / (x - 1) by positivity)
    rw [Real.log_div hx0.ne' hx1.ne'] at this
    rw [hLdef]
    refine le_trans (le_of_eq ?_) this
    field_simp
    ring
  have he := Real.add_one_le_exp ((s - 1) * L)
  have hp : 0 < x ^ (-s) := Real.rpow_pos_of_pos hx0 _
  have hxL : 1 ≤ x * L := by
    have := mul_le_mul_of_nonneg_left hL hx0.le
    rwa [mul_one_div_cancel hx0.ne'] at this
  rw [h1, h2]
  have hq : 0 < x * x ^ (-s) := by positivity
  have : (s - 1) * 1 ≤ (s - 1) * (x * L) := mul_le_mul_of_nonneg_left hxL (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left he hq.le]

lemma zeta_partial (s : ℝ) (hs : 1 < s) (X : ℕ) (hX : 2 ≤ X) :
    ∑ n ∈ Finset.Icc 2 X, (n : ℝ) ^ (-s) ≤
      2 ^ (-s) + ((2 : ℝ) ^ (1 - s) - (X : ℝ) ^ (1 - s)) / (s - 1) := by
  have hs1 : 0 < s - 1 := by linarith
  induction X, hX using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega)]
    have hk' : (1 : ℝ) < ((k + 1 : ℕ) : ℝ) := by
      push_cast; have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have := zeta_step s _ hs hk'
    have e : ((k + 1 : ℕ) : ℝ) - 1 = k := by push_cast; ring
    rw [e] at this
    have ht : ((k + 1 : ℕ) : ℝ) ^ (-s) ≤
        ((k : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by
      rw [le_div_iff₀ hs1]; linarith
    have eq : ((2 : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) =
        ((2 : ℝ) ^ (1 - s) - (k : ℝ) ^ (1 - s)) / (s - 1) +
          ((k : ℝ) ^ (1 - s) - ((k + 1 : ℕ) : ℝ) ^ (1 - s)) / (s - 1) := by ring
    rw [eq]; linarith

theorem zeta_tail (s : ℝ) (hs : 1 < s) (X : ℕ) :
    ∑ n ∈ Finset.Icc 2 X, (n : ℝ) ^ (-s) ≤ 2 ^ (-s) * (1 + 2 / (s - 1)) := by
  have hs1 : 0 < s - 1 := by linarith
  have h2 : (0 : ℝ) < 2 ^ (-s) := by positivity
  rcases lt_or_ge X 2 with hX | hX
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · refine le_trans (zeta_partial s hs X hX) ?_
    have hX0 : (0 : ℝ) ≤ (X : ℝ) ^ (1 - s) := by positivity
    have e : (2 : ℝ) ^ (1 - s) = 2 * 2 ^ (-s) := by
      rw [sub_eq_add_neg, Real.rpow_add (by norm_num), Real.rpow_one]
    rw [e, mul_add, mul_one, mul_div_assoc', mul_comm (2 ^ (-s)) 2]
    gcongr
    linarith

/-- Membership characterisation used to swap the double sum. -/
lemma pd_swap_iff (X n d : ℕ) :
    n ∈ Finset.Icc 1 X ∧ d ∈ n.properDivisors ↔
      n ∈ (Finset.Icc 2 (X / d)).image (fun m => d * m) ∧ d ∈ Finset.Icc 1 (X / 2) := by
  simp only [Finset.mem_Icc, Nat.mem_properDivisors, Finset.mem_image]
  constructor
  · rintro ⟨⟨hn1, hnX⟩, ⟨k, rfl⟩, hlt⟩
    have hd : 1 ≤ d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · subst h; simp at hn1
      · exact h
    have hk : 2 ≤ k := by
      by_contra h
      interval_cases k <;> simp at hlt hn1
    refine ⟨⟨k, ⟨hk, ?_⟩, rfl⟩, hd, ?_⟩
    · rw [Nat.le_div_iff_mul_le hd]; nlinarith
    · rw [Nat.le_div_iff_mul_le (by norm_num)]; nlinarith
  · rintro ⟨⟨m, ⟨hm2, hmX⟩, rfl⟩, hd1, hdX⟩
    rw [Nat.le_div_iff_mul_le hd1] at hmX
    refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨m, rfl⟩, by nlinarith⟩

lemma double_sum_swap (X : ℕ) (g : ℕ → ℕ → ℝ) :
    ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.properDivisors, g d n =
      ∑ d ∈ Finset.Icc 1 (X / 2), ∑ m ∈ Finset.Icc 2 (X / d), g d (d * m) := by
  rw [Finset.sum_comm' (t' := Finset.Icc 1 (X / 2))
    (s' := fun d => (Finset.Icc 2 (X / d)).image (fun m => d * m))
    (fun n d => pd_swap_iff X n d)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd1 : 1 ≤ d := (Finset.mem_Icc.mp hd).1
  rw [Finset.sum_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hd1 h

lemma dirichlet_aux (f : ℕ → ℝ) (a κ s ζ₁ : ℝ) (hf0 : ∀ n, 0 ≤ f n) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (_hs : 0 ≤ s) (hζ : ∀ Y : ℕ, ∑ n ∈ Finset.Icc 2 Y, (n : ℝ) ^ (-s) ≤ ζ₁)
    (hκζ : κ * ζ₁ < 1) (X : ℕ) :
    (∀ n, 1 ≤ n → n ≤ X → f n ≤ a + κ * ∑ d ∈ n.properDivisors, f d) →
    ∑ n ∈ Finset.Icc 1 X, f n * (n : ℝ) ^ (-s) ≤ a * (1 + ζ₁) / (1 - κ * ζ₁) := by
  have hζ0 : 0 ≤ ζ₁ := by simpa using hζ 0
  have hden : 0 < 1 - κ * ζ₁ := by linarith
  have hΦ : 0 ≤ a * (1 + ζ₁) / (1 - κ * ζ₁) := by positivity
  obtain ⟨Φ, hΦdef⟩ : ∃ Φ, Φ = a * (1 + ζ₁) / (1 - κ * ζ₁) := ⟨_, rfl⟩
  rw [← hΦdef] at hΦ ⊢
  have hΦeq : Φ = a * (1 + ζ₁) + κ * ζ₁ * Φ := by
    have h := div_mul_cancel₀ (a * (1 + ζ₁)) hden.ne'
    rw [← hΦdef] at h
    linear_combination h
  have hw : ∀ n : ℕ, 0 ≤ (n : ℝ) ^ (-s) := fun n => by positivity
  induction X using Nat.strong_induction_on with
  | _ X ih =>
  intro hrec
  rcases Nat.eq_zero_or_pos X with hX | hX
  · subst hX; simpa using hΦ
  -- step 1: apply the recursion termwise
  have h1 : ∑ n ∈ Finset.Icc 1 X, f n * (n : ℝ) ^ (-s) ≤
      a * ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-s) +
        κ * ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.properDivisors, f d * (n : ℝ) ^ (-s) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n hn => ?_
    obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
    rw [← Finset.sum_mul, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right (hrec n hn1 hnX) (hw n)
  -- step 2: the plain zeta sum
  have h2 : ∑ n ∈ Finset.Icc 1 X, (n : ℝ) ^ (-s) ≤ 1 + ζ₁ := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega)]
    have : Finset.Ioc 1 X = Finset.Icc 2 X := rfl
    rw [this]
    simpa using hζ X
  -- step 3: the double sum
  have h3 : ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.properDivisors, f d * (n : ℝ) ^ (-s) ≤ ζ₁ * Φ := by
    rw [double_sum_swap X (fun d n => f d * (n : ℝ) ^ (-s))]
    have hstep : ∀ d ∈ Finset.Icc 1 (X / 2),
        ∑ m ∈ Finset.Icc 2 (X / d), f d * ((d * m : ℕ) : ℝ) ^ (-s) ≤
          ζ₁ * (f d * (d : ℝ) ^ (-s)) := by
      intro d _
      have e : ∀ m : ℕ, f d * ((d * m : ℕ) : ℝ) ^ (-s) =
          (f d * (d : ℝ) ^ (-s)) * (m : ℝ) ^ (-s) := by
        intro m
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]; ring
      simp_rw [e]
      rw [← Finset.mul_sum, mul_comm ζ₁]
      exact mul_le_mul_of_nonneg_left (hζ _) (mul_nonneg (hf0 d) (hw d))
    refine le_trans (Finset.sum_le_sum hstep) ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ hζ0
    exact ih (X / 2) (by omega) (fun n h1 h2 => hrec n h1 (by omega))
  calc ∑ n ∈ Finset.Icc 1 X, f n * (n : ℝ) ^ (-s)
      ≤ a * (1 + ζ₁) + κ * (ζ₁ * Φ) := by
        refine le_trans h1 (add_le_add ?_ ?_)
        · exact mul_le_mul_of_nonneg_left h2 ha
        · exact mul_le_mul_of_nonneg_left h3 hκ
    _ = Φ := by linarith [hΦeq]

theorem dirichlet_induction (f : ℕ → ℝ) (a κ s ζ₁ : ℝ) (hf0 : ∀ n, 0 ≤ f n) (ha : 0 ≤ a) (hκ : 0 ≤ κ)
    (hs : 0 ≤ s) (hζ : ∀ Y : ℕ, ∑ n ∈ Finset.Icc 2 Y, (n : ℝ) ^ (-s) ≤ ζ₁) (hκζ : κ * ζ₁ < 1) (X : ℕ)
    (hrec : ∀ n, 1 ≤ n → n ≤ X → f n ≤ a + κ * ∑ d ∈ n.properDivisors, f d) :
    ∑ n ∈ Finset.Icc 1 X, f n * (n : ℝ) ^ (-s) ≤ a * (1 + ζ₁) / (1 - κ * ζ₁) :=
  dirichlet_aux f a κ s ζ₁ hf0 ha hκ hs hζ hκζ X hrec

end FactorCounting.Num
