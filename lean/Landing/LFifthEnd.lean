import Landing.LSlowEnd

/-!
# The last inequality with a further fast count `S`

`slow_end_five` is `slow_end` with a further count `S` (the count of 7) that satisfies `U ≤ G (S + Q)`.
-/

namespace FactorCounting.Slow

lemma core_five (P Q c K U V Z S W l m T : ℕ) (hT24 : 24 ≤ T)
    (hTU : 961 * T ^ 8 + 2 * (2 * P + Q + K + 7) ^ 2 < U) (hUP : P + Q + c + K + 1 ≤ U)
    (hgle : ∀ x, x ≤ U ^ 3 → G x ≤ T * x)
    (h1 : U ≤ G (Z + Q)) (h1' : U ≤ G (S + Q)) (h2 : min U Z ≤ G (V + 3)) (h3 : V ≤ G (U + 3))
    (h4 : Z ≤ G (U + 3)) (h5 : W ≤ 8 * (1 + G (c + 2 * U + V + Z))) (h6 : l ≤ G (m + 1))
    (h7 : (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W))
    (h8 : min U (min V (min Z S)) ≤ 2 * l + K) : False := by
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
  have hA' : U ≤ T * S + T * Q := by
    rcases Nat.lt_or_ge U S with h | h
    · have := Nat.le_mul_of_pos_left S (show 0 < T by omega)
      omega
    · have := hgle (S + Q) (by omega)
      have e : T * (S + Q) = T * S + T * Q := by ring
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
  have hTS : T * S ≤ T * T * S := Nat.mul_le_mul_right _ hTle
  have hTTU' : U ≤ T * T * U := hTU1.trans hTTU
  have key1 : U ≤ T * min U Z + T * Q := by
    rcases min_cases U Z with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he] <;> omega
  have key2 : U ≤ T * T * V + 3 * (T * T) + T * Q := by
    have h9 : T * min U Z ≤ T * (T * V + T * 3) := Nat.mul_le_mul_left _ hB
    have e : T * (T * V + T * 3) = T * T * V + 3 * (T * T) := by ring
    omega
  have key3 : U ≤ T * T * min U (min V (min Z S)) + 3 * (T * T) + T * Q := by
    rcases min_cases U (min V (min Z S)) with ⟨he, _⟩ | ⟨he, _⟩ <;> rw [he]
    · omega
    · rcases min_cases V (min Z S) with ⟨he2, _⟩ | ⟨he2, _⟩ <;> rw [he2]
      · exact key2
      · rcases min_cases Z S with ⟨he3, _⟩ | ⟨he3, _⟩ <;> rw [he3] <;> omega
  have hfin : U ≤ T ^ 3 * (2 * a + (2 * P + Q + K + 7)) := by
    have e1 : T * T * min U (min V (min Z S)) ≤ T * T * (2 * (T * (a + P + 2)) + K) :=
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

/-- **The last inequality, with a further count `S`.** -/
theorem slow_end_five (P Q c K : ℕ) : ∃ U₀ : ℕ, ∀ U V Z S W l m : ℕ,
    U ≤ G (Z + Q) →
    U ≤ G (S + Q) →
    min U Z ≤ G (V + 3) →
    V ≤ G (U + 3) →
    Z ≤ G (U + 3) →
    W ≤ 8 * (1 + G (c + 2 * U + V + Z)) →
    l ≤ G (m + 1) →
    (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W) →
    min U (min V (min Z S)) ≤ 2 * l + K →
    U < U₀ := by
  obtain ⟨N, hN⟩ := growth 961 (2 * (2 * P + Q + K + 7) ^ 2)
  refine ⟨2 ^ N + P + Q + c + K + 1, ?_⟩
  intro U V Z S W l m h1 h1' h2 h3 h4 h5 h6 h7 h8
  by_contra hcon
  have hN1 : 1 ≤ 2 ^ N := Nat.one_le_two_pow
  have hlog : N ≤ Nat.log 2 U := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hpow : 2 ^ Nat.log 2 U ≤ U := Nat.pow_log_le_self 2 (by omega)
  exact core_five P Q c K U V Z S W l m (12 * (Nat.log 2 U + 2)) (by omega) (lt_of_lt_of_le (hN _ hlog) hpow)
    (by omega) (fun x hx => G_le hx) h1 h1' h2 h3 h4 h5 h6 h7 h8

end FactorCounting.Slow
