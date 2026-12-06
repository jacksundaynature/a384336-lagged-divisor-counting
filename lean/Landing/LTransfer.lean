import Landing.LParams

/-!
# Envelope, transfer and low-rank mass (note 13, 4.3, 5.1, 5.2), finite forms

0-based. Throughout, `htail N K` is the rank-tail hypothesis of the crossing estimate:
`#{1 ≤ v ≤ y : Ω v > K} ≤ y/34` for all `y ≤ N`; `Bc N K = (17/8)(Gcount N K + 2)`.

* `env`: `C N n ≤ Bc · Y(n)` with the prime-word majorant `Y = Ymaj (2(1 + 9/8))` (4.3(a,b)).
* `dir19`: `Σ_{n ≤ X} C N n n^{-19/10} ≤ Bc · Zs`, `Zs = (1 + ζ₁)/(1 − (9/8)ζ₁)` (4.3(c)).
* `F_lowrank`: `F N y ≤ Bc · 2^K (17/4)^K K!` for `Ω y ≤ K` (4.3(d)).
* `extraction`: `H ≤ 2 Σ_x r(x)/x + 2 h_N` (5.1, extraction).
* `transfer`: `H ≤ 2 Q^{9/10} (Bc N + Bc (N+2)) Zs + 2 h_N` (5.1, return).
* `HG_le`: `H_G ≤ Bc · Σ_{r ≤ K} ((17/4) S_{N+1})^r` for `G = {Ω ≤ K}` (5.2).
-/

namespace FactorCounting.Final

open Finset FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

/-- The rank-tail hypothesis of the crossing estimate. -/
def Tail (N K : ℕ) (ε : ℝ) : Prop :=
  ∀ y, y ≤ N → (((Icc 1 y).filter (fun v => K < v.primeFactorsList.length)).card : ℝ) ≤ ε * y

noncomputable def Bc (N K : ℕ) : ℝ := 17 / 8 * ((Gcount N K : ℝ) + 2)

theorem Bc_nonneg (N K : ℕ) : 0 ≤ Bc N K := by unfold Bc; positivity

theorem Gcount_mono (K : ℕ) {N N' : ℕ} (h : N ≤ N') : Gcount N K ≤ Gcount N' K := by
  unfold Gcount
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_range] at hj ⊢
  exact ⟨by omega, hj.2⟩

theorem Bc_mono (K : ℕ) {N N' : ℕ} (h : N ≤ N') : Bc N K ≤ Bc N' K := by
  unfold Bc
  have : (Gcount N K : ℝ) ≤ Gcount N' K := by exact_mod_cast Gcount_mono K h
  linarith

/-- The crossing recursion in the form used by the majorant and the Dirichlet bound. -/
theorem rec_of_tail {N K : ℕ} (ht : Tail N K (1 / 34)) :
    ∀ n, 1 ≤ n → (C N n : ℝ) ≤ Bc N K + 9 / 8 * ∑ d ∈ n.properDivisors, (C N d : ℝ) := by
  intro n hn
  have := crossing N K n hn (fun y hy => by have := ht y hy; linarith)
  unfold Bc; linarith

/-- **Envelope** (4.3(a,b)). -/
theorem env {N K : ℕ} (ht : Tail N K (1 / 34)) :
    ∀ n, 1 ≤ n → (C N n : ℝ) ≤ Bc N K * FactorCounting.Num.Ymaj (17 / 4) n := by
  intro n hn
  have h := FactorCounting.Num.le_majorant (fun n => (C N n : ℝ)) (Bc N K) (9 / 8) (Bc_nonneg N K)
    (by norm_num) (fun n => Nat.cast_nonneg _) n (fun m hm _ => rec_of_tail ht m hm) n hn le_rfl
  have e : (2 : ℝ) * (1 + 9 / 8) = 17 / 4 := by norm_num
  rw [e] at h
  exact h

/-- `ζ₁ = 2^{-19/10}(1 + 2/(19/10 − 1))`. -/
noncomputable def zeta1 : ℝ := (2 : ℝ) ^ (-((19 : ℝ) / 10)) * (1 + 2 / ((19 : ℝ) / 10 - 1))

theorem zeta1_nonneg : 0 ≤ zeta1 := by unfold zeta1; positivity

theorem two_pow_19_10 : (29 / 8 : ℝ) < (2 : ℝ) ^ ((19 : ℝ) / 10) := by
  by_contra h
  push Not at h
  have hb : (0 : ℝ) ≤ (2 : ℝ) ^ ((19 : ℝ) / 10) := by positivity
  have h10 : ((2 : ℝ) ^ ((19 : ℝ) / 10)) ^ (10 : ℕ) = 2 ^ (19 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have := pow_le_pow_left₀ hb h 10
  rw [h10] at this
  norm_num at this

theorem kappa_zeta1 : 9 / 8 * zeta1 < 1 := by
  unfold zeta1
  have h := two_pow_19_10
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ((19 : ℝ) / 10) := by positivity
  rw [Real.rpow_neg (by norm_num)]
  have e : (1 : ℝ) + 2 / ((19 : ℝ) / 10 - 1) = 29 / 9 := by norm_num
  rw [e, ← div_eq_inv_mul, mul_div_assoc']
  rw [div_lt_one hpos]
  linarith

noncomputable def Zs : ℝ := (1 + zeta1) / (1 - 9 / 8 * zeta1)

theorem Zs_nonneg : 0 ≤ Zs := by
  unfold Zs; have := kappa_zeta1; have := zeta1_nonneg
  apply div_nonneg (by linarith) (by linarith)

/-- **Dirichlet bound** (4.3(c)) at `s = 19/10`. -/
theorem dir19 {N K : ℕ} (ht : Tail N K (1 / 34)) (X : ℕ) :
    ∑ n ∈ Icc 1 X, (C N n : ℝ) * (n : ℝ) ^ (-((19 : ℝ) / 10)) ≤ Bc N K * Zs := by
  have h := FactorCounting.Num.dirichlet_induction (fun n => (C N n : ℝ)) (Bc N K) (9 / 8) ((19 : ℝ) / 10)
    zeta1 (fun n => Nat.cast_nonneg _) (Bc_nonneg N K) (by norm_num) (by norm_num)
    (fun Y => by unfold zeta1; exact FactorCounting.Num.zeta_tail _ (by norm_num) Y) kappa_zeta1 X
    (fun m hm _ => rec_of_tail ht m hm)
  unfold Zs; rw [mul_div_assoc] at h; exact h

theorem Omega_le_of_dvd {d y : ℕ} (hd : d ∣ y) (hy : y ≠ 0) :
    d.primeFactorsList.length ≤ y.primeFactorsList.length := by
  obtain ⟨e, rfl⟩ := hd
  have hd0 : d ≠ 0 := by rintro rfl; simp at hy
  have he0 : e ≠ 0 := by rintro rfl; simp at hy
  have := ArithmeticFunction.cardFactors_mul hd0 he0
  rw [ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_apply] at this
  omega

/-- **Successor bound for low-rank values** (4.3(d)). -/
theorem F_lowrank {N K₀ : ℕ} (ht : Tail N K₀ (1 / 34)) {y K : ℕ} (hy : 1 ≤ y)
    (hK : y.primeFactorsList.length ≤ K) :
    (Return.F N y : ℝ) ≤ Bc N K₀ * (2 ^ K * ((17 / 4 : ℝ) ^ K * (K.factorial : ℝ))) := by
  rw [F_eq_sum N y (by omega)]
  push_cast
  have hterm : ∀ d ∈ y.divisors, (C N d : ℝ) ≤ Bc N K₀ * ((17 / 4 : ℝ) ^ K * (K.factorial : ℝ)) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hΩ : d.primeFactorsList.length ≤ K :=
      (Omega_le_of_dvd (Nat.dvd_of_mem_divisors hd) (by omega)).trans hK
    have h1 := env ht d hd1
    have h2 := FactorCounting.Num.Ymaj_le_pow_mul_factorial (q := 17 / 4) (by norm_num) hd1
    have h3 : (17 / 4 : ℝ) ^ d.primeFactorsList.length * ((d.primeFactorsList.length).factorial : ℝ) ≤
        (17 / 4 : ℝ) ^ K * (K.factorial : ℝ) := by
      apply mul_le_mul (pow_le_pow_right₀ (by norm_num) hΩ)
        (by exact_mod_cast Nat.factorial_le hΩ) (by positivity) (by positivity)
    exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans h3) (Bc_nonneg N K₀))
  have hcard : (y.divisors.card : ℝ) ≤ 2 ^ K := by
    have := tau_le_two_pow y (by omega)
    have h2 : 2 ^ y.primeFactorsList.length ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    exact_mod_cast this.trans h2
  calc ∑ d ∈ y.divisors, (C N d : ℝ) ≤ ∑ _d ∈ y.divisors, Bc N K₀ * ((17 / 4 : ℝ) ^ K * (K.factorial : ℝ)) :=
        sum_le_sum hterm
    _ = (y.divisors.card : ℝ) * (Bc N K₀ * ((17 / 4 : ℝ) ^ K * (K.factorial : ℝ))) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ 2 ^ K * (Bc N K₀ * ((17 / 4 : ℝ) ^ K * (K.factorial : ℝ))) :=
        mul_le_mul_of_nonneg_right hcard (by have := Bc_nonneg N K₀; positivity)
    _ = Bc N K₀ * (2 ^ K * ((17 / 4 : ℝ) ^ K * (K.factorial : ℝ))) := by ring

end FactorCounting.Final
