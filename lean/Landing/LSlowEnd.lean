import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.Order.Ring.Nat

/-!
# `slow_end`: the growth contradiction for a slow fourth emitter

Natural numbers only. `U, V, Z` are the counts of 3, 4, 5; `ℓ` is the smallest of `U, V, Z` and the count of the
fourth emitter (up to a constant); `m` is the number of primes `≤ ℓ`; `W` is the total count of 6, …, 10. With
`G m = 4 m (log₂ m + 4)`, the inequalities below hold for bounded `U` only. So the smallest of `U, V, Z` is larger than
`2ℓ + K` when `U` is large.
-/

namespace FactorCounting.Slow

/-- The inverse of Chebyshev's bound. -/
def G (m : ℕ) : ℕ := 4 * m * (Nat.log 2 m + 4)

lemma G_le {U x : ℕ} (hx : x ≤ U ^ 3) : G x ≤ 12 * (Nat.log 2 U + 2) * x := by
  have h1 : U < 2 ^ (Nat.log 2 U + 1) := Nat.lt_pow_succ_log_self (by norm_num) U
  have h2 : U ^ 3 < 2 ^ (3 * (Nat.log 2 U + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : Nat.log 2 x < 3 * (Nat.log 2 U + 1) := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp
    · exact Nat.log_lt_of_lt_pow h.ne' (lt_of_le_of_lt hx h2)
  unfold G
  calc 4 * x * (Nat.log 2 x + 4) ≤ 4 * x * (3 * (Nat.log 2 U + 2)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 12 * (Nat.log 2 U + 2) * x := by ring

lemma growth (D K : ℕ) : ∃ N : ℕ, ∀ l, N ≤ l → D * (12 * (l + 2)) ^ 8 + K < 2 ^ l := by
  obtain ⟨B, hB⟩ : ∃ B, B = D * (12 ^ 8 * 17 ^ 8) + K := ⟨_, rfl⟩
  refine ⟨16 * (B + 1), fun l hl => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = l / 16 := ⟨_, rfl⟩
  have h1 : l + 2 ≤ 17 * 2 ^ j := by
    have := Nat.lt_two_pow_self (n := j); omega
  have h2 : B < 2 ^ (8 * j) := by
    have := Nat.lt_two_pow_self (n := 8 * j); omega
  have h3 : 2 ^ (8 * j) * 2 ^ (8 * j) ≤ 2 ^ l := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (12 * (l + 2)) ^ 8 ≤ 12 ^ 8 * 17 ^ 8 * 2 ^ (8 * j) := by
    calc (12 * (l + 2)) ^ 8 ≤ (12 * (17 * 2 ^ j)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      _ = 12 ^ 8 * 17 ^ 8 * 2 ^ (8 * j) := by rw [mul_comm 8 j, pow_mul]; ring
  have h5 : K ≤ K * 2 ^ (8 * j) := Nat.le_mul_of_pos_right _ (by positivity)
  calc D * (12 * (l + 2)) ^ 8 + K
      ≤ D * (12 ^ 8 * 17 ^ 8 * 2 ^ (8 * j)) + K * 2 ^ (8 * j) :=
        Nat.add_le_add (Nat.mul_le_mul_left D h4) h5
    _ = B * 2 ^ (8 * j) := by rw [hB]; ring
    _ < 2 ^ (8 * j) * 2 ^ (8 * j) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ ≤ 2 ^ l := h3

/-- The last step: `U ≤ T³(2a + R)` and `a² ≤ 120 T² U` bound `U`. -/
lemma final_contra (U T a R : ℕ) (h1 : U ≤ T ^ 3 * (2 * a + R)) (h2 : a * a ≤ 120 * T ^ 2 * U)
    (h3 : 961 * T ^ 8 + 2 * R ^ 2 < U) (hT : 1 ≤ T) : False := by
  have h6 : T ^ 6 ≤ T ^ 8 := Nat.pow_le_pow_right hT (by norm_num)
  have hsq : U * U ≤ (T ^ 3 * (2 * a + R)) * (T ^ 3 * (2 * a + R)) := Nat.mul_le_mul h1 h1
  have hab := two_mul_le_add_sq (2 * a) R
  have hexp : (T ^ 3 * (2 * a + R)) * (T ^ 3 * (2 * a + R)) ≤ 8 * T ^ 6 * (a * a) + 2 * T ^ 6 * R ^ 2 := by
    calc (T ^ 3 * (2 * a + R)) * (T ^ 3 * (2 * a + R))
        = T ^ 6 * ((2 * a) ^ 2 + R ^ 2 + 2 * (2 * a) * R) := by ring
      _ ≤ T ^ 6 * ((2 * a) ^ 2 + R ^ 2 + ((2 * a) ^ 2 + R ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hab _)
      _ = 8 * T ^ 6 * (a * a) + 2 * T ^ 6 * R ^ 2 := by ring
  have h4 : 8 * T ^ 6 * (a * a) ≤ 960 * T ^ 8 * U := by
    calc 8 * T ^ 6 * (a * a) ≤ 8 * T ^ 6 * (120 * T ^ 2 * U) := Nat.mul_le_mul_left _ h2
      _ = 960 * T ^ 8 * U := by ring
  have h5 : 2 * T ^ 6 * R ^ 2 ≤ 2 * R ^ 2 * U := by
    calc 2 * T ^ 6 * R ^ 2 = 2 * R ^ 2 * T ^ 6 := by ring
      _ ≤ 2 * R ^ 2 * U := Nat.mul_le_mul_left _ (by omega)
  have h7 : U * (961 * T ^ 8 + 2 * R ^ 2) < U * U := Nat.mul_lt_mul_of_pos_left h3 (by omega)
  have h8 := Nat.zero_le (T ^ 8 * U)
  have h9 : U * (961 * T ^ 8 + 2 * R ^ 2) = 961 * (T ^ 8 * U) + 2 * R ^ 2 * U := by ring
  have h10 : 960 * T ^ 8 * U = 960 * (T ^ 8 * U) := by ring
  omega

lemma core (P Q c K U V Z W l m T : ℕ) (hT24 : 24 ≤ T)
    (hTU : 961 * T ^ 8 + 2 * (2 * P + Q + K + 7) ^ 2 < U) (hUP : P + Q + c + K + 1 ≤ U)
    (hgle : ∀ x, x ≤ U ^ 3 → G x ≤ T * x)
    (h1 : U ≤ G (Z + Q)) (h2 : min U Z ≤ G (V + 3)) (h3 : V ≤ G (U + 3))
    (h4 : Z ≤ G (U + 3)) (h5 : W ≤ 8 * (1 + G (c + 2 * U + V + Z))) (h6 : l ≤ G (m + 1))
    (h7 : (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W))
    (h8 : min U (min V Z) ≤ 2 * l + K) : False := by
  have hT2 : T * T ≤ T ^ 8 := by
    calc T * T = T ^ 2 := by ring
      _ ≤ T ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hTT : 961 * (T * T) < U := by
    have := Nat.le_add_right (961 * T ^ 8) (2 * (2 * P + Q + K + 7) ^ 2); omega
  have hTU1 : U ≤ T * U := Nat.le_mul_of_pos_left U (by omega)
  have hT576 : 576 ≤ T * T := Nat.mul_le_mul hT24 hT24
  have hTle : T ≤ T * T := Nat.le_mul_self T
  have hUle : U ≤ U * U := Nat.le_mul_self U
  have hcube : 6 * (T * U) ≤ U ^ 3 := by
    have h6T : 6 * T ≤ U * U := by omega
    calc 6 * (T * U) = 6 * T * U := by ring
      _ ≤ U * U * U := Nat.mul_le_mul_right _ h6T
      _ = U ^ 3 := by ring
  have hT3U : T * 3 ≤ T * U := Nat.mul_le_mul_left _ (by omega)
  have hg3 := hgle (U + 3) (by omega)
  have hTU3 : T * (U + 3) = T * U + T * 3 := by ring
  have hV : V ≤ 2 * (T * U) := by omega
  have hZ : Z ≤ 2 * (T * U) := by omega
  have hA : U ≤ T * Z + T * Q := by
    have := hgle (Z + Q) (by omega)
    have e : T * (Z + Q) = T * Z + T * Q := by ring
    omega
  have hB : min U Z ≤ T * V + T * 3 := by
    have := hgle (V + 3) (by omega)
    have e : T * (V + 3) = T * V + T * 3 := by ring
    omega
  have hW : W ≤ 8 + 48 * (T * T * U) := by
    have h := hgle (c + 2 * U + V + Z) (by omega)
    have h' : T * (c + 2 * U + V + Z) ≤ T * (6 * (T * U)) := Nat.mul_le_mul_left _ (by omega)
    have e : T * (6 * (T * U)) = 6 * (T * T * U) := by ring
    omega
  have hTTU : T * U ≤ T * T * U := Nat.mul_le_mul_right _ hTle
  have hS : 2 * (U + V + Z + W) ≤ 120 * (T * T * U) := by omega
  obtain ⟨a, ha⟩ : ∃ a, a = m - P - 1 := ⟨_, rfl⟩
  have haa : a * a ≤ 120 * (T * T * U) := by
    have : a * a ≤ (m - P) * (m - P - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have haU : a ≤ U := by
    by_contra hh
    have h9 : U * U < a * a := Nat.mul_self_lt_mul_self (by omega)
    have h10 : 120 * (T * T) * U ≤ U * U := Nat.mul_le_mul_right _ (by omega)
    have e : 120 * (T * T) * U = 120 * (T * T * U) := by ring
    omega
  have hl : l ≤ T * (a + P + 2) :=
    (h6.trans (hgle _ (by omega))).trans (Nat.mul_le_mul_left _ (by omega))
  have hTZ : T * Z ≤ T * T * Z := Nat.mul_le_mul_right _ hTle
  have hTTU' : U ≤ T * T * U := hTU1.trans hTTU
  have key1 : U ≤ T * min U Z + T * Q := by
    rcases min_cases U Z with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> omega
  have key2 : U ≤ T * T * V + 3 * (T * T) + T * Q := by
    have h9 : T * min U Z ≤ T * (T * V + T * 3) := Nat.mul_le_mul_left _ hB
    have e : T * (T * V + T * 3) = T * T * V + 3 * (T * T) := by ring
    omega
  have key3 : U ≤ T * T * min U (min V Z) + 3 * (T * T) + T * Q := by
    rcases min_cases U (min V Z) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · omega
    · rcases min_cases V Z with ⟨he2, _⟩ | ⟨he2, _⟩ <;> rw [he2]
      · exact key2
      · omega
  have hfin : U ≤ T ^ 3 * (2 * a + (2 * P + Q + K + 7)) := by
    have e1 : T * T * min U (min V Z) ≤ T * T * (2 * (T * (a + P + 2)) + K) :=
      Nat.mul_le_mul_left _ (by omega)
    have hT3 : T * T ≤ T * T * T := Nat.le_mul_of_pos_right _ (by omega)
    have e3 : T * T * K ≤ T * T * T * K := Nat.mul_le_mul_right _ hT3
    have e4 : T * Q ≤ T * T * T * Q := Nat.mul_le_mul_right _ (hTle.trans hT3)
    have e5 : T * T * (2 * (T * (a + P + 2)) + K) = 2 * (T * T * T * a) + 2 * (T * T * T * P)
        + 4 * (T * T * T) + T * T * K := by ring
    have e6 : T ^ 3 * (2 * a + (2 * P + Q + K + 7)) = 2 * (T * T * T * a) + 2 * (T * T * T * P)
        + T * T * T * Q + T * T * T * K + 7 * (T * T * T) := by ring
    omega
  refine final_contra U T a _ hfin ?_ hTU (by omega)
  have e : 120 * T ^ 2 * U = 120 * (T * T * U) := by ring
  omega

/-- **The last inequality.** -/
theorem slow_end (P Q c K : ℕ) : ∃ U₀ : ℕ, ∀ U V Z W l m : ℕ,
    U ≤ G (Z + Q) →
    min U Z ≤ G (V + 3) →
    V ≤ G (U + 3) →
    Z ≤ G (U + 3) →
    W ≤ 8 * (1 + G (c + 2 * U + V + Z)) →
    l ≤ G (m + 1) →
    (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W) →
    min U (min V Z) ≤ 2 * l + K →
    U < U₀ := by
  obtain ⟨N, hN⟩ := growth 961 (2 * (2 * P + Q + K + 7) ^ 2)
  refine ⟨2 ^ N + P + Q + c + K + 1, ?_⟩
  intro U V Z W l m h1 h2 h3 h4 h5 h6 h7 h8
  by_contra hcon
  have hN1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hlog : N ≤ Nat.log 2 U := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
  exact core P Q c K U V Z W l m (12 * (Nat.log 2 U + 2)) (by omega) (lt_of_lt_of_le (hN _ hlog) hpow)
    (by omega) (fun x hx => G_le hx) h1 h2 h3 h4 h5 h6 h7 h8

end FactorCounting.Slow
