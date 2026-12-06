import Landing.LCross3

/-!
# The parameters of the final assembly (note 13, §9)

All are explicit functions of the horizon `N`:
`ell N = ⌊log₂ N⌋`, `ell2 N = ⌊log₂ (ell N + 1)⌋`, `yN N = ⌊√(ell N)⌋ + 1`, `Ly N = ⌊log_{yN N + 1} N⌋`,
the divisor bound `Tb N = (ell N + 1)^(yN N) · 2^(Ly N)`, the rank cutoffs
`K5 N` (return lemma, 6.4), `Kc N` (crossing, 4.2), `Kx N` (extraction, 5.1), and `Sb N = 9/2 + 4 log(ell N + 1)`
(a bound for `Σ_{p ≤ N} 1/p`).
-/

namespace FactorCounting.Final

open Finset

def ell (N : ℕ) : ℕ := Nat.log 2 N
def ell2 (N : ℕ) : ℕ := Nat.log 2 (ell N + 1)
def yN (N : ℕ) : ℕ := Nat.sqrt (ell N) + 1
def Ly (N : ℕ) : ℕ := Nat.log (yN N + 1) N
def Tb (N : ℕ) : ℕ := (ell N + 1) ^ (yN N) * 2 ^ (Ly N)
def K5 (N : ℕ) : ℕ := 2 * Ly N + 3 * yN N * (ell2 N + 1) + 36 * (ell2 N + 1) + 50
def Kc (N : ℕ) : ℕ := 36 * (ell2 N + 1) + 64
def Kx (N : ℕ) : ℕ := 40 * (ell2 N + 1) + 80
noncomputable def Sb (N : ℕ) : ℝ := 9 / 2 + 4 * Real.log (ell N + 1)

/-- The divisor bound for all `n ≤ N`. -/
theorem tau_le_Tb {N n : ℕ} (hn : 1 ≤ n) (hnN : n ≤ N) : n.divisors.card ≤ Tb N := by
  have h := FactorCounting.Num.card_divisors_le_split n (yN N) (by unfold yN; omega) hn
  refine h.trans ?_
  unfold Tb
  apply Nat.mul_le_mul
  · apply Nat.pow_le_pow_left
    have : Nat.log 2 n ≤ ell N := Nat.log_mono_right hnN
    omega
  · apply Nat.pow_le_pow_right (by norm_num)
    exact Nat.log_mono_right hnN

/-- `Σ_{p ≤ X} 1/p ≤ Sb N` for `X ≤ N`. -/
theorem S_le_Sb {N X : ℕ} (hX : X ≤ N) : ∑ p ∈ Nat.primesLE X, (1 : ℝ) / p ≤ Sb N := by
  refine (FactorCounting.Num.sum_inv_primes_le X).trans ?_
  unfold Sb
  have h1 : Nat.log 2 X ≤ ell N := Nat.log_mono_right hX
  have h2 : ((Nat.log 2 X : ℕ) : ℝ) + 1 ≤ (ell N : ℝ) + 1 := by exact_mod_cast (show Nat.log 2 X + 1 ≤ ell N + 1 by omega)
  have h3 : Real.log ((Nat.log 2 X : ℕ) + 1) ≤ Real.log ((ell N : ℝ) + 1) :=
    Real.log_le_log (by positivity) h2
  linarith

end FactorCounting.Final
