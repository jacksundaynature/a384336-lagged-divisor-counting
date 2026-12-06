import Landing.LCross

/-!
# Prime inversion: unconditional and outside `3ℕ ∪ 4ℕ` (note 13, 3.2, 3.4)

0-based. `Return.F n x = #{j ≤ n : A j ∣ x}`; `Ω x = x.primeFactorsList.length`.

* `inv_uncond`: `C N x ≤ (1 + R_N (C (N+2) 3 + 2)) + R_N Σ_{d proper} C N d`, `R_N = 4 (log₂(3N + 10) + 4)`.
* `Lam c k`: `Lam c 0 = 3`, `Lam c (k+1) = 1 + 4m(log₂ m + 4)` with `m = c + 1 + 2^(k+1) Lam c k`.
* `F_le_Lam` (under `h5`): there is `c` with `F t x ≤ Lam c (Ω x)` for every `t` and every `x ≥ 1` with
  `3 ∤ x`, `4 ∤ x`.
-/

namespace FactorCounting.Cross

open Finset FactorCounting.Adjoin FactorCounting.Return

local notation3 "A" => OMA.S_oeis_a384336.a

theorem C_le_F (n x : ℕ) : C n x ≤ Return.F n x := by have := F_split n x; omega

theorem tau_le_two_pow (x : ℕ) (hx : x ≠ 0) : x.divisors.card ≤ 2 ^ x.primeFactorsList.length := by
  rw [Nat.card_divisors hx, ← ArithmeticFunction.cardFactors_apply,
    ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum, Nat.support_factorization,
    ← prod_pow_eq_pow_sum]
  apply prod_le_prod' (fun p _ => ?_)
  exact Nat.lt_two_pow_self

/-- The inversion step: `π(F − 1) ≤ m` gives `F − 1 ≤ 4 m (log₂ m + 4)`. -/
theorem F_le_of_pi (n x m : ℕ) (hm : 1 ≤ m)
    (h : ((range (Return.F n x)).filter Nat.Prime).card ≤ m) :
    Return.F n x ≤ 1 + 4 * m * (Nat.log 2 m + 4) := by
  rcases Nat.eq_zero_or_pos (Return.F n x) with h0 | hpos
  · omega
  · rw [← primeCounting_F n x hpos] at h
    have := FactorCounting.Num.le_of_primeCounting_le _ m hm h
    omega

/-- `R_N = 4 (log₂(3N + 10) + 4)`. -/
def RN (N : ℕ) : ℕ := 4 * (Nat.log 2 (3 * N + 10) + 4)

/-- **Unconditional inversion** (note 13, 3.2). -/
theorem inv_uncond (N x : ℕ) (hx : 1 ≤ x) :
    C N x ≤ (1 + RN N * (C (N + 2) 3 + 2)) + RN N * ∑ d ∈ x.properDivisors, C N d := by
  have hev := event_count N x Nat.Prime Nat.not_prime_zero
  have hpo := prime_outputs_uncond N x
  have hP := P_eq_sum N x (by omega)
  set P := ∑ d ∈ x.properDivisors, C N d
  set m := C (N + 2) 3 + 2 + P with hm
  have hpi : ((range (Return.F N x)).filter Nat.Prime).card ≤ m := by omega
  have hF := F_le_of_pi N x m (by omega) hpi
  have hFN := Return.F_le N x
  have hC3 : C (N + 2) 3 ≤ N + 3 := by
    unfold C; exact (card_filter_le _ _).trans (by simp)
  have hmle : m ≤ 3 * N + 10 := by omega
  have hlog : Nat.log 2 m ≤ Nat.log 2 (3 * N + 10) := Nat.log_mono_right hmle
  have hCF := C_le_F N x
  have : 4 * m * (Nat.log 2 m + 4) ≤ RN N * m := by
    unfold RN
    have := Nat.mul_le_mul_left (4 * m) (show Nat.log 2 m + 4 ≤ Nat.log 2 (3 * N + 10) + 4 by omega)
    nlinarith
  have e : RN N * m = RN N * (C (N + 2) 3 + 2) + RN N * P := by rw [hm]; ring
  omega

/-! ## Outside `3ℕ ∪ 4ℕ` under `h5` -/

/-- The recursive bound `Lam c k`. -/
def Lam (c : ℕ) : ℕ → ℕ
  | 0 => 3
  | k + 1 => 1 + 4 * (c + 1 + 2 ^ (k + 1) * Lam c k) * (Nat.log 2 (c + 1 + 2 ^ (k + 1) * Lam c k) + 4)

theorem Lam_succ (c k : ℕ) : Lam c (k + 1) =
    1 + 4 * (c + 1 + 2 ^ (k + 1) * Lam c k) * (Nat.log 2 (c + 1 + 2 ^ (k + 1) * Lam c k) + 4) := rfl

theorem Lam_mono_succ (c k : ℕ) : Lam c k ≤ Lam c (k + 1) := by
  rw [Lam_succ]
  have : Lam c k ≤ 2 ^ (k + 1) * Lam c k := Nat.le_mul_of_pos_left _ (by positivity)
  nlinarith

theorem Lam_mono (c : ℕ) {k l : ℕ} (h : k ≤ l) : Lam c k ≤ Lam c l := by
  induction l with
  | zero => rw [Nat.le_zero.mp h]
  | succ l ih =>
    rcases Nat.lt_or_ge k (l + 1) with hk | hk
    · exact (ih (by omega)).trans (Lam_mono_succ c l)
    · rw [show k = l + 1 by omega]

theorem C_one_le (t : ℕ) : C t 1 ≤ 3 := by
  rcases Nat.lt_or_ge t 3 with h | h
  · have := C_mono 1 (show t ≤ 3 by omega); rw [C_one le_rfl] at this; exact this
  · rw [C_one h]

section W2

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

/-- **Inversion outside `3ℕ ∪ 4ℕ`** (note 13, 3.4). -/
theorem F_le_Lam : ∃ c, ∀ t x, 1 ≤ x → ¬ 3 ∣ x → ¬ 4 ∣ x →
    Return.F t x ≤ Lam c x.primeFactorsList.length := by
  obtain ⟨c, hc⟩ := prime_outputs_W2 h5
  refine ⟨c, fun t x => ?_⟩
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro hx h3 h4
    rcases Nat.lt_or_ge x 2 with hx2 | hx2
    · rw [show x = 1 by omega]
      have : Return.F t 1 = C t 1 := by
        rw [F_eq_sum t 1 (by norm_num)]; simp
      rw [this]
      simp only [Nat.primeFactorsList_one, List.length_nil, Lam]
      exact C_one_le t
    · -- the proper divisors
      have hx0 : x ≠ 0 := by omega
      obtain ⟨k, hk⟩ : ∃ k, x.primeFactorsList.length = k + 1 := by
        have : 0 < x.primeFactorsList.length := by
          rw [← ArithmeticFunction.cardFactors_apply]
          exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
        exact ⟨_, (Nat.succ_pred_eq_of_pos this).symm⟩
      have hprop : ∀ d ∈ x.properDivisors, C t d ≤ Lam c k := by
        intro d hd
        obtain ⟨hdx, hdlt⟩ := Nat.mem_properDivisors.mp hd
        have hd0 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdx (by omega)
        have hcd := C_le_F t d
        have h3d : ¬ 3 ∣ d := fun h => h3 (h.trans hdx)
        have h4d : ¬ 4 ∣ d := fun h => h4 (h.trans hdx)
        have hFd := ih d hdlt hd0 h3d h4d
        -- Ω d ≤ k
        obtain ⟨e, he⟩ := hdx
        have he0 : e ≠ 0 := by rintro rfl; omega
        have he2 : 2 ≤ e := by
          by_contra h; push Not at h
          interval_cases e
          · exact he0 rfl
          · omega
        have hΩ := ArithmeticFunction.cardFactors_mul (m := d) (n := e) (by omega) he0
        rw [← he, ArithmeticFunction.cardFactors_apply, ArithmeticFunction.cardFactors_apply,
          ArithmeticFunction.cardFactors_apply] at hΩ
        have hpos : 0 < e.primeFactorsList.length := by
          rw [← ArithmeticFunction.cardFactors_apply]
          exact ArithmeticFunction.cardFactors_pos_iff_one_lt.mpr (by omega)
        have : d.primeFactorsList.length ≤ k := by omega
        exact hcd.trans (hFd.trans (Lam_mono c this))
      have hP : Return.F t x - C t x ≤ 2 ^ (k + 1) * Lam c k := by
        rw [P_eq_sum t x hx0]
        calc ∑ d ∈ x.properDivisors, C t d ≤ ∑ _d ∈ x.properDivisors, Lam c k := sum_le_sum hprop
          _ = x.properDivisors.card * Lam c k := by rw [sum_const, smul_eq_mul]
          _ ≤ 2 ^ (k + 1) * Lam c k := by
            apply Nat.mul_le_mul_right
            have h1 := tau_le_two_pow x hx0
            rw [hk] at h1
            have h2 : x.properDivisors.card < x.divisors.card := by
              rw [← Nat.cons_self_properDivisors hx0, card_cons]; omega
            omega
      have hev := event_count t x Nat.Prime Nat.not_prime_zero
      have hpo := hc t x (fun h => h3 (by rw [h])) (fun h => h4 (by rw [h]))
      set m := c + 1 + 2 ^ (k + 1) * Lam c k with hm
      have hpi : ((range (Return.F t x)).filter Nat.Prime).card ≤ m := by omega
      have hF := F_le_of_pi t x m (by omega) hpi
      rw [hk, Lam_succ]
      exact hF

end W2

end FactorCounting.Cross
