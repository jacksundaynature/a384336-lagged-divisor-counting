import Mathlib

/-!
# `six_end`: the final growth contradiction

With `g m = 4 m (log₂ m + 4)`, the seven hypotheses force `U ≤ T³ (a + K)` and
`a² ≤ 18 T² U` with `T = 12 (log₂ U + 2)`, hence `U ≲ T⁸`, which fails for large `U`
since `U ≥ 2^(log₂ U)`.
-/

namespace FactorCounting.Six

def g (m : ℕ) : ℕ := 4 * m * (Nat.log 2 m + 4)

/-- `g x ≤ 12 (log₂ U + 2) x` whenever `x ≤ U³`. -/
lemma g_le {U x : ℕ} (hx : x ≤ U ^ 3) :
    g x ≤ 12 * (Nat.log 2 U + 2) * x := by
  have h1 : U < 2 ^ (Nat.log 2 U + 1) := Nat.lt_pow_succ_log_self (by norm_num) U
  have h2 : U ^ 3 < 2 ^ (3 * (Nat.log 2 U + 1)) := by
    rw [mul_comm, pow_mul]; exact Nat.pow_lt_pow_left h1 (by norm_num)
  have h3 : Nat.log 2 x < 3 * (Nat.log 2 U + 1) := by
    rcases Nat.eq_zero_or_pos x with h | h
    · subst h; simp
    · exact Nat.log_lt_of_lt_pow h.ne' (lt_of_le_of_lt hx h2)
  unfold g
  calc 4 * x * (Nat.log 2 x + 4) ≤ 4 * x * (3 * (Nat.log 2 U + 2)) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 12 * (Nat.log 2 U + 2) * x := by ring

/-- Exponential beats the degree-8 polynomial. -/
lemma growth (K : ℕ) : ∃ N : ℕ, ∀ ℓ, N ≤ ℓ →
    37 * (12 * (ℓ + 2)) ^ 8 + 2 * K ^ 2 < 2 ^ ℓ := by
  obtain ⟨B, hB⟩ : ∃ B, B = 37 * 12 ^ 8 * 17 ^ 8 + 2 * K ^ 2 := ⟨_, rfl⟩
  refine ⟨16 * (B + 1), fun ℓ hℓ => ?_⟩
  obtain ⟨j, hj⟩ : ∃ j, j = ℓ / 16 := ⟨_, rfl⟩
  have hjB : B + 1 ≤ j := by omega
  have h1 : ℓ + 2 ≤ 17 * 2 ^ j := by
    have := Nat.lt_two_pow_self (n := j); omega
  have h2 : B < 2 ^ (8 * j) := by
    have := Nat.lt_two_pow_self (n := 8 * j); omega
  have h3 : 2 ^ (8 * j) * 2 ^ (8 * j) ≤ 2 ^ ℓ := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : (12 * (ℓ + 2)) ^ 8 ≤ 12 ^ 8 * 17 ^ 8 * 2 ^ (8 * j) := by
    calc (12 * (ℓ + 2)) ^ 8 ≤ (12 * (17 * 2 ^ j)) ^ 8 := Nat.pow_le_pow_left (by omega) 8
      _ = 12 ^ 8 * 17 ^ 8 * 2 ^ (8 * j) := by rw [mul_comm 8 j, pow_mul]; ring
  have h5 : 2 * K ^ 2 ≤ 2 * K ^ 2 * 2 ^ (8 * j) := Nat.le_mul_of_pos_right _ (by positivity)
  calc 37 * (12 * (ℓ + 2)) ^ 8 + 2 * K ^ 2
      ≤ 37 * (12 ^ 8 * 17 ^ 8 * 2 ^ (8 * j)) + 2 * K ^ 2 * 2 ^ (8 * j) :=
        Nat.add_le_add (Nat.mul_le_mul_left 37 h4) h5
    _ = B * 2 ^ (8 * j) := by rw [hB]; ring
    _ < 2 ^ (8 * j) * 2 ^ (8 * j) := Nat.mul_lt_mul_of_pos_right h2 (by positivity)
    _ ≤ 2 ^ ℓ := h3

/-- The final numerical contradiction. -/
lemma final_contra (U T a K : ℕ) (h1 : U ≤ T ^ 3 * (a + K)) (h2 : a * a ≤ 18 * T ^ 2 * U)
    (h3 : 37 * T ^ 8 + 2 * K ^ 2 < U) (hT : 1 ≤ T) : False := by
  have h6 : T ^ 6 ≤ T ^ 8 := Nat.pow_le_pow_right hT (by norm_num)
  have hT8 : 1 ≤ T ^ 8 := Nat.one_le_pow _ _ hT
  have hsq : U * U ≤ (T ^ 3 * (a + K)) * (T ^ 3 * (a + K)) := Nat.mul_le_mul h1 h1
  have hab := two_mul_le_add_sq a K
  have hexp : (T ^ 3 * (a + K)) * (T ^ 3 * (a + K)) ≤ 2 * T ^ 6 * (a * a) + 2 * T ^ 6 * K ^ 2 := by
    calc (T ^ 3 * (a + K)) * (T ^ 3 * (a + K)) = T ^ 6 * (a ^ 2 + K ^ 2 + 2 * a * K) := by ring
      _ ≤ T ^ 6 * (a ^ 2 + K ^ 2 + (a ^ 2 + K ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_left hab _)
      _ = 2 * T ^ 6 * (a * a) + 2 * T ^ 6 * K ^ 2 := by ring
  have h4 : 2 * T ^ 6 * (a * a) ≤ 36 * T ^ 8 * U := by
    calc 2 * T ^ 6 * (a * a) ≤ 2 * T ^ 6 * (18 * T ^ 2 * U) := Nat.mul_le_mul_left _ h2
      _ = 36 * T ^ 8 * U := by ring
  have h5 : 2 * T ^ 6 * K ^ 2 ≤ 2 * K ^ 2 * U := by
    calc 2 * T ^ 6 * K ^ 2 = 2 * K ^ 2 * T ^ 6 := by ring
      _ ≤ 2 * K ^ 2 * U := Nat.mul_le_mul_left _ (by omega)
  have h7 : U * (37 * T ^ 8 + 2 * K ^ 2) < U * U := Nat.mul_lt_mul_of_pos_left h3 (by omega)
  have h8 : 0 < T ^ 8 * U := Nat.mul_pos (by omega) (by omega)
  nlinarith

/-- The core argument, with `g` abstracted to any `G` satisfying `G x ≤ T x` on `[0, U³]`. -/
lemma core (G : ℕ → ℕ) (P Q c U V Z W m T : ℕ) (hT24 : 24 ≤ T)
    (hTU : 37 * T ^ 8 + 2 * (P + Q + 5) ^ 2 < U) (hUP : P + Q + c + 1 ≤ U)
    (hgle : ∀ x, x ≤ U ^ 3 → G x ≤ T * x)
    (h1 : U + 2 ≤ G (Z + Q)) (h2 : min U Z ≤ G (V + 3)) (h3 : V ≤ G (U + 3))
    (h4 : Z ≤ G (U + 3)) (h5 : W ≤ 1 + G (c + V)) (h6 : min U (min V Z) ≤ G (m + 1))
    (h7 : (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W)) : False := by
  have hT2 : T * T ≤ T ^ 8 := by
    calc T * T = T ^ 2 := by ring
      _ ≤ T ^ 8 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have h37 : 37 * T ^ 8 < U := lt_of_le_of_lt (Nat.le_add_right _ _) hTU
  have hTT : 37 * (T * T) < U := by linarith
  have hTU1 : U ≤ T * U := Nat.le_mul_of_pos_left U (by omega)
  have hT576 : 576 ≤ T * T := Nat.mul_le_mul hT24 hT24
  have hU3le : 3 ≤ U := by omega
  have hTle : T ≤ T * T := Nat.le_mul_self T
  have hUle : U ≤ U * U := Nat.le_mul_self U
  have hcube : 3 * T * U ≤ U ^ 3 := by
    have h3T : 3 * T ≤ U * U := by linarith
    calc 3 * T * U ≤ U * U * U := Nat.mul_le_mul_right _ h3T
      _ = U ^ 3 := by ring
  have hU3 : U + 3 ≤ U ^ 3 := by linarith
  have hT3U : T * 3 ≤ T * U := Nat.mul_le_mul_left _ hU3le
  have hg3 := hgle (U + 3) hU3
  have hV : V ≤ 2 * T * U := by linarith
  have hZ : Z ≤ 2 * T * U := by linarith
  have hZQ : Z + Q ≤ U ^ 3 := by linarith
  have hA : U ≤ T * Z + T * Q := by
    have := hgle (Z + Q) hZQ; linarith
  have hV3 : V + 3 ≤ U ^ 3 := by linarith
  have hB : min U Z ≤ T * V + 3 * T := by
    have := hgle (V + 3) hV3; linarith
  have hcV : c + V ≤ U ^ 3 := by linarith
  have hW : W ≤ 1 + T * (c + V) := by
    have := hgle (c + V) hcV; omega
  have hTcV : T * (c + V) ≤ T * (U + 2 * T * U) := Nat.mul_le_mul_left _ (by omega)
  have hTTU : T * U ≤ T * T * U := Nat.mul_le_mul_right _ hTle
  have hS : 2 * (U + V + Z + W) ≤ 18 * T ^ 2 * U := by linarith
  obtain ⟨a, ha⟩ : ∃ a, a = m - P - 1 := ⟨_, rfl⟩
  have haa : a * a ≤ 18 * T ^ 2 * U := by
    have : a * a ≤ (m - P) * (m - P - 1) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have h18 : 18 * T ^ 2 * U ≤ U * U := Nat.mul_le_mul_right _ (by linarith)
  have haU : a ≤ U := by
    by_contra hh0
    have hh : U < a := Nat.lt_of_not_le hh0
    have : U * U < a * a := Nat.mul_self_lt_mul_self hh
    linarith
  have hm : m + 1 ≤ a + P + 2 := by omega
  have hm3 : m + 1 ≤ U ^ 3 := by linarith
  have hC : min U (min V Z) ≤ T * (m + 1) := le_trans h6 (hgle _ hm3)
  have hTTU' : U ≤ T * T * U := Nat.le_mul_of_pos_left U (by omega)
  have hTZ : T * Z ≤ T * T * Z := Nat.mul_le_mul_right _ hTle
  have n1 := Nat.zero_le (T * Q)
  have n2 := Nat.zero_le (3 * T * T)
  have n3 := Nat.zero_le (T * Z)
  have n4 := Nat.zero_le (T * V)
  have n5 := Nat.zero_le (T * T * V)
  have key1 : U ≤ T * min U Z + T * Q := by
    rcases min_cases U Z with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> linarith
  have key2 : U ≤ T * T * V + 3 * T * T + T * Q := by
    have : T * min U Z ≤ T * (T * V + 3 * T) := Nat.mul_le_mul_left _ hB
    linarith
  have key3 : U ≤ T * T * min U (min V Z) + 3 * T * T + T * Q := by
    rcases min_cases U (min V Z) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · linarith
    · rcases min_cases V Z with ⟨he2, _⟩ | ⟨he2, _⟩ <;> rw [he2]
      · exact key2
      · linarith
  have hfin : U ≤ T ^ 3 * (a + (P + Q + 5)) := by
    have e1 : T * T * min U (min V Z) ≤ T * T * (T * (m + 1)) := Nat.mul_le_mul_left _ hC
    have e2 : T * T * (T * (m + 1)) ≤ T * T * (T * (a + P + 2)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    have hT3 : T ≤ T * T * T := Nat.le_mul_of_pos_left T (by omega)
    have hT3' : T * T ≤ T * T * T := Nat.le_mul_of_pos_right _ (by omega)
    have e4 : T * Q ≤ T * T * T * Q := Nat.mul_le_mul_right _ hT3
    have e5 : T ^ 3 = T * T * T := by ring
    have n6 := Nat.zero_le (T * T * T * a)
    have n7 := Nat.zero_le (T * T * T * P)
    rw [e5]; linarith
  exact final_contra U T a (P + Q + 5) hfin haa hTU (by omega)

theorem six_end (P Q c : ℕ) : ∃ U₀ : ℕ, ∀ U V Z W m : ℕ,
    U + 2 ≤ g (Z + Q) →
    min U Z ≤ g (V + 3) →
    V ≤ g (U + 3) →
    Z ≤ g (U + 3) →
    W ≤ 1 + g (c + V) →
    min U (min V Z) ≤ g (m + 1) →
    (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W) →
    U < U₀ := by
  obtain ⟨N, hN⟩ := growth (P + Q + 5)
  refine ⟨2 ^ N + P + Q + c + 1, ?_⟩
  intro U V Z W m h1 h2 h3 h4 h5 h6 h7
  by_contra hcon
  have hcon' : 2 ^ N + P + Q + c + 1 ≤ U := Nat.le_of_not_lt hcon
  have hN1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hlog : N ≤ Nat.log 2 U := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
  have hbig := lt_of_lt_of_le (hN _ hlog) hpow
  exact core g P Q c U V Z W m (12 * (Nat.log 2 U + 2)) (by omega) hbig (by omega)
    (fun x hx => g_le hx) h1 h2 h3 h4 h5 h6 h7

end FactorCounting.Six
