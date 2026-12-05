import Landing.PCount

/-!
# A124056: the value 5 occurs infinitely often

ANS-008 §6 (by an independent AI model), checked in reviews/ANS-009. Assume 5 occurs only finitely often.
* Then only finitely many primes occur three times, so every large prime occurs exactly twice (from 3 and 4), 7
  occurs finitely often, the first `2p` precedes `p`, and so on (`PW2`).
* The four counting inequalities (`PCount`) relate `U = occ N 3`, `V = occ N 4`, `W = occ N 6` and the number `s`
  of large primes `≤ min (U+2) (V+3)`.
* With Chebyshev's bound `x^9 ≤ π(x)^10` for large `x`, they force `s` to be bounded, while `s → ∞`.
-/

namespace FactorCounting.Parent

open FactorCounting Real

/-- Chebyshev: `n ^ 9 ≤ π(n) ^ 10` for large `n`. -/
theorem pi_pow : ∃ X0 : ℕ, ∀ n : ℕ, X0 ≤ n → n ^ 9 ≤ (Nat.primeCounting n) ^ 10 := by
  refine ⟨40 ^ 20, fun n hn => ?_⟩
  have hx : ((40 : ℝ) ^ 20) ≤ (n : ℝ) := by exact_mod_cast hn
  set x : ℝ := (n : ℝ) with hxdef
  have hx1 : 1 < x := by have : (1 : ℝ) < 40 ^ 20 := by norm_num
                         linarith
  have hx0 : 0 < x := by linarith
  set t : ℝ := x ^ ((1 : ℝ) / 20) with htdef
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have htx : t ^ 20 = x := by
    rw [htdef, ← Real.rpow_natCast, ← Real.rpow_mul hx0.le]; norm_num
  have ht40 : 40 ≤ t := by
    have h : (40 : ℝ) ^ 20 ≤ t ^ 20 := by rw [htx]; exact hx
    exact (pow_le_pow_iff_left₀ (by norm_num) ht0.le (by norm_num)).mp h
  set w : ℝ := t ^ 19 with hwdef
  have hxw : x = t * w := by rw [← htx, hwdef]; ring
  have hw40 : 40 * t ≤ w := by
    have h1 : t ^ 2 ≤ t ^ 19 := pow_le_pow_right₀ (by linarith) (by norm_num)
    have h2 : 40 * t ≤ t ^ 2 := by nlinarith
    linarith
  have hlogx : Real.log x ≤ 20 * t := by
    have := Real.log_le_rpow_div hx0.le (show (0 : ℝ) < 1 / 20 by norm_num)
    rw [← htdef] at this
    linarith
  have hlogx0 : 0 < Real.log x := Real.log_pos hx1
  have hlog1 : Real.log (x + 1) ≤ 1 + 20 * t := by
    have h2x : x + 1 ≤ 2 * x := by linarith
    have := Real.log_le_log (by linarith) h2x
    rw [Real.log_mul (by norm_num) hx0.ne'] at this
    have hl2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9; linarith
    linarith
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  set A : ℝ := x * Real.log 2 - Real.log (x + 1) with hA
  have hAbig : 20 * t * t ^ 18 ≤ A := by
    have e : 20 * t * t ^ 18 = 20 * w := by rw [hwdef]; ring
    rw [e, hA]
    have hw0 : 0 ≤ w := by linarith
    have h1 : 0.69 * x ≤ x * Real.log 2 := by nlinarith
    have h2 : 27.6 * w ≤ 0.69 * x := by rw [hxw]; nlinarith
    linarith
  have hpi := Chebyshev.pi_ge n
  rw [← hxdef] at hpi
  have hstep : t ^ 18 ≤ A / Real.log x := by
    rw [le_div_iff₀ hlogx0]
    have : t ^ 18 * Real.log x ≤ t ^ 18 * (20 * t) :=
      mul_le_mul_of_nonneg_left hlogx (by positivity)
    nlinarith
  have hpi' : t ^ 18 ≤ (Nat.primeCounting n : ℝ) := hstep.trans hpi
  have h10 : (t ^ 18) ^ 10 ≤ (Nat.primeCounting n : ℝ) ^ 10 :=
    pow_le_pow_left₀ (by positivity) hpi' 10
  have e9 : (t ^ 18) ^ 10 = x ^ 9 := by rw [← htx]; ring
  rw [e9] at h10
  have h11 : (n : ℝ) ^ 9 ≤ (Nat.primeCounting n : ℝ) ^ 10 := h10
  exact_mod_cast h11

/-- Large primes versus all primes. -/
theorem pi_le_G (P x : ℕ) : Nat.primeCounting x ≤ G P x + (P + 1) := by
  classical
  have hπ : Nat.primeCounting x = ((Finset.range (x + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow]
  rw [hπ]
  have hsub : (Finset.range (x + 1)).filter Nat.Prime ⊆
      (Finset.range (x + 1)).filter (fun p => p.Prime ∧ P < p) ∪ Finset.range (P + 1) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hp ⊢
    by_cases h : P < p
    · exact Or.inl ⟨hp.1, hp.2, h⟩
    · exact Or.inr (by omega)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at this
  unfold G
  exact this

/-- The exponent chain: a polynomial gap forces `s` to be bounded. -/
theorem chain {s Y Z1 Z2 C : ℕ} (h0 : s ^ 2 ≤ C * Y) (h1 : Y ^ 9 ≤ C * Z1 ^ 10)
    (h2 : Z1 ^ 9 ≤ C * Z2 ^ 10) (h3 : Z2 ^ 9 ≤ C * s ^ 10) : s ≤ C ^ 1000 := by
  have a1 : s ^ 18 ≤ C ^ 10 * Z1 ^ 10 := by
    calc s ^ 18 = (s ^ 2) ^ 9 := by rw [← pow_mul]
      _ ≤ (C * Y) ^ 9 := Nat.pow_le_pow_left h0 9
      _ = C ^ 9 * Y ^ 9 := by rw [mul_pow]
      _ ≤ C ^ 9 * (C * Z1 ^ 10) := Nat.mul_le_mul_left _ h1
      _ = C ^ 10 * Z1 ^ 10 := by ring
  have a2 : s ^ 162 ≤ C ^ 100 * Z2 ^ 100 := by
    calc s ^ 162 = (s ^ 18) ^ 9 := by rw [← pow_mul]
      _ ≤ (C ^ 10 * Z1 ^ 10) ^ 9 := Nat.pow_le_pow_left a1 9
      _ = C ^ 90 * (Z1 ^ 9) ^ 10 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      _ ≤ C ^ 90 * (C * Z2 ^ 10) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 10)
      _ = C ^ 100 * Z2 ^ 100 := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  have a3 : s ^ 1458 ≤ C ^ 1000 * s ^ 1000 := by
    calc s ^ 1458 = (s ^ 162) ^ 9 := by rw [← pow_mul]
      _ ≤ (C ^ 100 * Z2 ^ 100) ^ 9 := Nat.pow_le_pow_left a2 9
      _ = C ^ 900 * (Z2 ^ 9) ^ 100 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      _ ≤ C ^ 900 * (C * s ^ 10) ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 100)
      _ = C ^ 1000 * s ^ 1000 := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs]; exact Nat.zero_le _
  have hpos : 0 < s ^ 1000 := pow_pos hs 1000
  have e : s ^ 1458 = s ^ 458 * s ^ 1000 := by rw [← pow_add]
  rw [e] at a3
  have a4 : s ^ 458 ≤ C ^ 1000 := Nat.le_of_mul_le_mul_right a3 hpos
  exact (Nat.le_self_pow (by norm_num) s).trans a4

theorem pow9_max {a b c Z : ℕ} (ha : a ^ 9 ≤ Z ^ 10) (hb : b ^ 9 ≤ Z ^ 10) (hc : c ^ 9 ≤ Z ^ 10) :
    (max (max a b) c) ^ 9 ≤ Z ^ 10 := by
  rcases le_total a b with h1 | h1 <;> rcases le_total (max a b) c with h2 | h2 <;>
    simp_all [max_eq_left, max_eq_right]

theorem sum_le_three_max (a b c : ℕ) : a + b + c ≤ 3 * max (max a b) c := by
  have := le_max_left (max a b) c
  have := le_max_right (max a b) c
  have := le_max_left a b
  have := le_max_right a b
  omega

/-- From `s.choose 2 ≤ R` to `s ^ 2 ≤ 2 R + s`. -/
theorem sq_le_of_choose {s R : ℕ} (h : s.choose 2 ≤ R) : s ^ 2 ≤ 2 * R + s := by
  rw [Nat.choose_two_right] at h
  have hev := Nat.even_mul_pred_self s
  have e2 : 2 * (s * (s - 1) / 2) = s * (s - 1) := Nat.two_mul_div_two_of_even hev
  rcases Nat.eq_zero_or_pos s with h0 | hpos
  · subst h0; simp
  have e3 : s ^ 2 = s * (s - 1) + s := by
    rw [sq]
    obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
    simp [Nat.add_sub_cancel]; ring
  omega

/-- **ANS-008 (31)**: the value 5 occurs infinitely often in A124056. -/
theorem five_infinite : {n : ℕ | F n = 5}.Infinite := by
  classical
  intro hfin
  obtain ⟨T5, hT5'⟩ := hfin.bddAbove
  have hT5 : ∀ n, F n = 5 → n ≤ T5 := fun n hn => hT5' hn
  obtain ⟨T7, hT7⟩ := seven_bound hT5
  set P := T5 + T7 + 10 with hP
  set E := P + 1 with hE
  obtain ⟨X0, hX0⟩ := pi_pow
  have hGb : ∀ x, X0 ≤ x → x ^ 9 ≤ (G P x + E) ^ 10 := by
    intro x hx
    exact (hX0 x hx).trans (Nat.pow_le_pow_left (pi_le_G P x) 10)
  set C : ℕ := 2 ^ 19 * 3 ^ 9 with hC
  set K : ℕ := C ^ 1000 with hK
  set x0 : ℕ := (K + 2 * E) ^ 10 + X0 + 2 * E + 1 with hx0
  have hGx0 : K + E < G P x0 := by
    have h1 := hGb x0 (by omega)
    have h2 : (K + 2 * E) ^ 10 < x0 ^ 9 := by
      have : x0 ≤ x0 ^ 9 := Nat.le_self_pow (by norm_num) x0
      omega
    have h3 : (K + 2 * E) ^ 10 < (G P x0 + E) ^ 10 := lt_of_lt_of_le h2 h1
    have := lt_of_pow_lt_pow_left₀ 10 (Nat.zero_le _) h3
    omega
  -- a time N where both counts are large
  obtain ⟨N3, hN3⟩ := occ_unbounded three_rec x0
  obtain ⟨N4, hN4⟩ := occ_unbounded (four_rec hT5) x0
  set N := N3 + N4 + 3 with hN
  set U := occ N 3 with hU
  set V := occ N 4 with hV
  set W := occ N 6 with hW
  have hUb : x0 ≤ U := hN3.trans (occ_mono' 3 (by omega))
  have hVb : x0 ≤ V := hN4.trans (occ_mono' 4 (by omega))
  have hA := count_A hT5 hT7 N
  have hB := count_B hT5 hT7 N
  have hCc := count_C hT5 hT7 (show 3 ≤ N by omega)
  have hD := count_D hT5 hT7 N
  have hA' : occ (N + 1) 4 ≤ V + 1 := occ_add_le 4 N 1
  have hB' : occ (N + 2) 3 ≤ U + 2 := occ_add_le 3 N 2
  have h31 : occ (N + 1) 3 ≤ U + 1 := occ_add_le 3 N 1
  have h61 : occ (N + 1) 6 ≤ W + 1 := occ_add_le 6 N 1
  rw [← hP] at hA hB hCc hD
  rw [← hU] at hA hD hCc
  rw [← hV] at hB hD
  rw [← hW] at hCc
  set L := min (U + 2) (V + 3) with hL
  set s := G P L with hs
  have hsK : K + E < s := lt_of_lt_of_le hGx0 (G_mono P (by omega))
  have hsL : s ≤ L + 1 := by
    rw [hs]; unfold G
    exact (Finset.card_filter_le _ _).trans (by simp)
  -- the square bound
  have hsq : s ^ 2 ≤ C * (U + V + W + 6) := by
    have := sq_le_of_choose hD
    have : s ^ 2 ≤ 3 * (U + V + W + 6) := by omega
    have hC3 : 3 ≤ C := by rw [hC]; norm_num
    nlinarith
  -- W in terms of U
  have hWU : W ^ 9 ≤ (U + E) ^ 10 := by
    by_cases hWX : X0 ≤ W
    · exact (hGb W hWX).trans (Nat.pow_le_pow_left (by omega) 10)
    · have : W ≤ U + E := by omega
      calc W ^ 9 ≤ (U + E) ^ 9 := Nat.pow_le_pow_left this 9
        _ ≤ (U + E) ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
  have hC1 : 1 ≤ C := by rw [hC]; norm_num
  rcases le_or_gt (U + 2) (V + 3) with hcase | hcase
  · -- L = U + 2
    have hLU : L = U + 2 := min_eq_left hcase
    have hsU : (U + 2) ^ 9 ≤ (s + E) ^ 10 := by
      rw [hs, hLU]; exact hGb (U + 2) (by omega)
    have hVU : (V + 3) ^ 9 ≤ (U + 2 + E) ^ 10 :=
      (hGb (V + 3) (by omega)).trans (Nat.pow_le_pow_left (by omega) 10)
    set Z := U + 2 + E with hZ
    have hmax : (max (max (U + 2) (V + 3)) (W + 1)) ^ 9 ≤ Z ^ 10 := by
      apply pow9_max
      · calc (U + 2) ^ 9 ≤ Z ^ 9 := Nat.pow_le_pow_left (by omega) 9
          _ ≤ Z ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      · exact hVU
      · by_cases hWX : X0 ≤ W + 1
        · exact (hGb (W + 1) hWX).trans (Nat.pow_le_pow_left (by
            have := G_mono P (show W + 1 ≤ W + 1 by omega)
            have hG1 : G P (W + 1) ≤ G P W + 1 := by
              unfold G
              rw [Finset.range_add_one, Finset.filter_insert]
              split_ifs
              · exact (Finset.card_insert_le _ _)
              · omega
            omega) 10)
        · calc (W + 1) ^ 9 ≤ Z ^ 9 := Nat.pow_le_pow_left (by omega) 9
            _ ≤ Z ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hY : (U + V + W + 6) ^ 9 ≤ C * Z ^ 10 := by
      have h3 := sum_le_three_max (U + 2) (V + 3) (W + 1)
      calc (U + V + W + 6) ^ 9 ≤ (3 * max (max (U + 2) (V + 3)) (W + 1)) ^ 9 :=
            Nat.pow_le_pow_left (by omega) 9
        _ = 3 ^ 9 * (max (max (U + 2) (V + 3)) (W + 1)) ^ 9 := by rw [mul_pow]
        _ ≤ 3 ^ 9 * Z ^ 10 := Nat.mul_le_mul_left _ hmax
        _ ≤ C * Z ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
    have hZZ : Z ^ 9 ≤ C * Z ^ 10 := by
      calc Z ^ 9 ≤ Z ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
        _ ≤ C * Z ^ 10 := Nat.le_mul_of_pos_left _ (by omega)
    have hZs : Z ^ 9 ≤ C * s ^ 10 := by
      calc Z ^ 9 ≤ (2 * (U + 2)) ^ 9 := Nat.pow_le_pow_left (by omega) 9
        _ = 2 ^ 9 * (U + 2) ^ 9 := by rw [mul_pow]
        _ ≤ 2 ^ 9 * (s + E) ^ 10 := Nat.mul_le_mul_left _ hsU
        _ ≤ 2 ^ 9 * (2 * s) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
        _ = 2 ^ 19 * s ^ 10 := by rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ C * s ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; exact Nat.le_mul_of_pos_right _ (by norm_num))
    have := chain hsq hY hZZ hZs
    omega
  · -- L = V + 3
    have hLV : L = V + 3 := min_eq_right hcase.le
    have hsV : (V + 3) ^ 9 ≤ (s + E) ^ 10 := by
      rw [hs, hLV]; exact hGb (V + 3) (by omega)
    have hUV : (U + 2) ^ 9 ≤ (V + 1 + E) ^ 10 :=
      (hGb (U + 2) (by omega)).trans (Nat.pow_le_pow_left (by omega) 10)
    set Z1 := U + 2 + E with hZ1
    set Z2 := V + 3 + E with hZ2
    have hmax : (max (max (U + 2) (V + 3)) (W + 1)) ^ 9 ≤ Z1 ^ 10 := by
      apply pow9_max
      · calc (U + 2) ^ 9 ≤ Z1 ^ 9 := Nat.pow_le_pow_left (by omega) 9
          _ ≤ Z1 ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      · calc (V + 3) ^ 9 ≤ Z1 ^ 9 := Nat.pow_le_pow_left (by omega) 9
          _ ≤ Z1 ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
      · by_cases hWX : X0 ≤ W + 1
        · exact (hGb (W + 1) hWX).trans (Nat.pow_le_pow_left (by
            have hG1 : G P (W + 1) ≤ G P W + 1 := by
              unfold G
              rw [Finset.range_add_one, Finset.filter_insert]
              split_ifs
              · exact (Finset.card_insert_le _ _)
              · omega
            omega) 10)
        · calc (W + 1) ^ 9 ≤ Z1 ^ 9 := Nat.pow_le_pow_left (by omega) 9
            _ ≤ Z1 ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have hY : (U + V + W + 6) ^ 9 ≤ C * Z1 ^ 10 := by
      have h3 := sum_le_three_max (U + 2) (V + 3) (W + 1)
      calc (U + V + W + 6) ^ 9 ≤ (3 * max (max (U + 2) (V + 3)) (W + 1)) ^ 9 :=
            Nat.pow_le_pow_left (by omega) 9
        _ = 3 ^ 9 * (max (max (U + 2) (V + 3)) (W + 1)) ^ 9 := by rw [mul_pow]
        _ ≤ 3 ^ 9 * Z1 ^ 10 := Nat.mul_le_mul_left _ hmax
        _ ≤ C * Z1 ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
    have hZ12 : Z1 ^ 9 ≤ C * Z2 ^ 10 := by
      calc Z1 ^ 9 ≤ (2 * (U + 2)) ^ 9 := Nat.pow_le_pow_left (by omega) 9
        _ = 2 ^ 9 * (U + 2) ^ 9 := by rw [mul_pow]
        _ ≤ 2 ^ 9 * (V + 1 + E) ^ 10 := Nat.mul_le_mul_left _ hUV
        _ ≤ 2 ^ 9 * Z2 ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
        _ ≤ C * Z2 ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
    have hZ2s : Z2 ^ 9 ≤ C * s ^ 10 := by
      calc Z2 ^ 9 ≤ (2 * (V + 3)) ^ 9 := Nat.pow_le_pow_left (by omega) 9
        _ = 2 ^ 9 * (V + 3) ^ 9 := by rw [mul_pow]
        _ ≤ 2 ^ 9 * (s + E) ^ 10 := Nat.mul_le_mul_left _ hsV
        _ ≤ 2 ^ 9 * (2 * s) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
        _ = 2 ^ 19 * s ^ 10 := by rw [mul_pow, ← mul_assoc, ← pow_add]
        _ ≤ C * s ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; exact Nat.le_mul_of_pos_right _ (by norm_num))
    have := chain hsq hY hZ12 hZ2s
    omega

end FactorCounting.Parent
