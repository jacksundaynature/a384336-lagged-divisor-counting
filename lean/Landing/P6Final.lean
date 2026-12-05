import Landing.P6Count
import FactorCounting.Bridge

/-!
# A124056: the value 6 occurs infinitely often

ANS-011 (by an independent AI model), checked in reviews/ANS-012. Assume 6 occurs only finitely often. Then 7 and
11 occur finitely often (`prime_bound`), and the counting inequalities of `P6Count` hold. With `x^9 ≤ π(x)^10`
they force the number `s` of large primes up to the smallest emitter frontier to be bounded (`chain4`), while
`s → ∞`.
-/

namespace FactorCounting.Parent

open FactorCounting

/-- A four-link exponent chain. -/
theorem chain4 {s Y Z1 Z2 Z3 C : ℕ} (h0 : s ^ 2 ≤ C * Y) (h1 : Y ^ 9 ≤ C * Z1 ^ 10)
    (h2 : Z1 ^ 9 ≤ C * Z2 ^ 10) (h3 : Z2 ^ 9 ≤ C * Z3 ^ 10) (h4 : Z3 ^ 9 ≤ C * s ^ 10) :
    s ≤ C ^ 10000 := by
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
  have a3 : s ^ 1458 ≤ C ^ 1000 * Z3 ^ 1000 := by
    calc s ^ 1458 = (s ^ 162) ^ 9 := by rw [← pow_mul]
      _ ≤ (C ^ 100 * Z2 ^ 100) ^ 9 := Nat.pow_le_pow_left a2 9
      _ = C ^ 900 * (Z2 ^ 9) ^ 100 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      _ ≤ C ^ 900 * (C * Z3 ^ 10) ^ 100 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 100)
      _ = C ^ 1000 * Z3 ^ 1000 := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  have a4 : s ^ 13122 ≤ C ^ 10000 * s ^ 10000 := by
    calc s ^ 13122 = (s ^ 1458) ^ 9 := by rw [← pow_mul]
      _ ≤ (C ^ 1000 * Z3 ^ 1000) ^ 9 := Nat.pow_le_pow_left a3 9
      _ = C ^ 9000 * (Z3 ^ 9) ^ 1000 := by rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      _ ≤ C ^ 9000 * (C * s ^ 10) ^ 1000 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h4 1000)
      _ = C ^ 10000 * s ^ 10000 := by rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
  rcases Nat.eq_zero_or_pos s with hs | hs
  · rw [hs]; exact Nat.zero_le _
  have hpos : 0 < s ^ 10000 := pow_pos hs 10000
  have e : s ^ 13122 = s ^ 3122 * s ^ 10000 := by rw [← pow_add]
  rw [e] at a4
  have a5 : s ^ 3122 ≤ C ^ 10000 := Nat.le_of_mul_le_mul_right a4 hpos
  exact (Nat.le_self_pow (by norm_num) s).trans a5

theorem pow_le_of_le {a b : ℕ} (h : a ≤ b) (hb : 1 ≤ b) : a ^ 9 ≤ b ^ 10 :=
  (Nat.pow_le_pow_left h 9).trans (Nat.pow_le_pow_right hb (by norm_num))

set_option maxHeartbeats 2000000 in
/-- **ANS-011**: the value 6 occurs infinitely often in A124056. -/
theorem six_infinite : {n : ℕ | F n = 6}.Infinite := by
  classical
  intro hfin
  obtain ⟨T6, hT6'⟩ := hfin.bddAbove
  have hT6 : ∀ n, F n = 6 → n ≤ T6 := fun n hn => hT6' hn
  obtain ⟨T7, hT7⟩ := prime_bound hT6 (q := 7) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨T11, hT11⟩ := prime_bound hT6 (q := 11) (by norm_num) (by norm_num) (by norm_num)
  set P := T6 + T7 + T11 + 20 with hP
  set E := P + 1 with hE
  obtain ⟨X0, hX0⟩ := pi_pow
  have hGb : ∀ x, X0 ≤ x → x ^ 9 ≤ (G P x + E) ^ 10 := by
    intro x hx
    exact (hX0 x hx).trans (Nat.pow_le_pow_left (pi_le_G P x) 10)
  set C : ℕ := 2 ^ 40 with hC
  set K : ℕ := C ^ 10000 with hK
  set x0 : ℕ := (K + 2 * E) ^ 10 + 2 * X0 + 2 * E + 10 with hx0
  have hGx0 : K + E < G P x0 := by
    have h1 := hGb x0 (by omega)
    have h2 : (K + 2 * E) ^ 10 < x0 ^ 9 := by
      have : x0 ≤ x0 ^ 9 := Nat.le_self_pow (by norm_num) x0
      omega
    have h3 : (K + 2 * E) ^ 10 < (G P x0 + E) ^ 10 := lt_of_lt_of_le h2 h1
    have := lt_of_pow_lt_pow_left₀ 10 (Nat.zero_le _) h3
    omega
  obtain ⟨N3, hN3⟩ := occ_unbounded three_rec x0
  obtain ⟨N4, hN4⟩ := occ_unbounded four_rec' x0
  obtain ⟨N5, hN5⟩ := occ_unbounded five_rec x0
  set N := N3 + N4 + N5 + 3 with hN
  set U := occ N 3 with hU
  set V := occ N 4 with hV
  set Z := occ N 5 with hZ
  set W8 := occ N 8 with hW8
  have hUb : x0 ≤ U := hN3.trans (occ_mono' 3 (by omega))
  have hVb : x0 ≤ V := hN4.trans (occ_mono' 4 (by omega))
  have hZb : x0 ≤ Z := hN5.trans (occ_mono' 5 (by omega))
  have a3 := c_first3 hT6 hT7 hT11 form3 (by norm_num) N
  have a4 := c_first3 hT6 hT7 hT11 form4 (by norm_num) N
  have a5 := c_first3 hT6 hT7 hT11 form5 (by norm_num) N
  have b3 := c_two_p hT6 hT7 hT11 form3 (by norm_num) N
  have b4 := c_two_p hT6 hT7 hT11 form4 (by norm_num) N
  have b5 := c_two_p hT6 hT7 hT11 form5 (by norm_num) N
  have cc := c_second4 hT6 hT7 hT11 N
  have dd := c_pairs hT6 hT7 hT11 N
  have ee := c_eight hT6 hT7 hT11 (show 3 ≤ N by omega)
  rw [← hP] at a3 a4 a5 b3 b4 b5 cc dd ee
  rw [← hU] at a3 b3 cc dd
  rw [← hV] at a4 b4 dd ee
  rw [← hZ] at a5 b5 cc dd
  rw [← hW8] at ee
  have o3 : occ (N + 2) 3 ≤ U + 2 := occ_add_le 3 N 2
  have o4 : occ (N + 2) 4 ≤ V + 2 := occ_add_le 4 N 2
  have o5 : occ (N + 2) 5 ≤ Z + 2 := occ_add_le 5 N 2
  have p3 : occ (N + 1) 3 ≤ U + 1 := occ_add_le 3 N 1
  have p4 : occ (N + 1) 4 ≤ V + 1 := occ_add_le 4 N 1
  have p5 : occ (N + 1) 5 ≤ Z + 1 := occ_add_le 5 N 1
  have p8 : occ (N + 1) 8 ≤ W8 + 1 := occ_add_le 8 N 1
  -- each emitter count is bounded by U and by Z
  have hbyU : ∀ w k, k ≤ 3 → G P (k + w) ≤ U + 2 → X0 ≤ w → w ^ 9 ≤ (U + 2 + E) ^ 10 := by
    intro w k hk h hw
    exact (hGb w hw).trans (Nat.pow_le_pow_left (by have := G_mono P (show w ≤ k + w by omega); omega) 10)
  have hbyZ : ∀ w k, 1 ≤ k → k ≤ 3 → G P ((k + w) / 2) ≤ Z + 2 → 2 * X0 ≤ w →
      w ^ 9 ≤ 2 ^ 9 * (Z + 2 + E) ^ 10 := by
    intro w k hk1 hk h hw
    have hx := hGb ((k + w) / 2) (by omega)
    calc w ^ 9 ≤ (2 * ((k + w) / 2)) ^ 9 := Nat.pow_le_pow_left (by omega) 9
      _ = 2 ^ 9 * ((k + w) / 2) ^ 9 := by rw [mul_pow]
      _ ≤ 2 ^ 9 * (Z + 2 + E) ^ 10 :=
          Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_left (by omega) 10))
  set Mx := max (max U V) Z with hMx
  set Kz := min U Z with hKz
  set Lm := min (min U V) Z with hLm
  set s := G P (min (min (2 + U) (3 + V)) (2 + Z)) with hs
  have hMU : Mx ^ 9 ≤ (U + 2 + E) ^ 10 := by
    rcases le_total U V with h1 | h1 <;> rcases le_total (max U V) Z with h2 | h2
    · rw [hMx, max_eq_right h2]; exact hbyU Z 2 (by norm_num) (a5.trans o3) (by omega)
    · rw [hMx, max_eq_left h2, max_eq_right h1]; exact hbyU V 3 (by norm_num) (a4.trans o3) (by omega)
    · rw [hMx, max_eq_right h2]; exact hbyU Z 2 (by norm_num) (a5.trans o3) (by omega)
    · rw [hMx, max_eq_left h2, max_eq_left h1]; exact hbyU U 2 (by norm_num) (a3.trans o3) (by omega)
  have hMZ : Mx ^ 9 ≤ 2 ^ 9 * (Z + 2 + E) ^ 10 := by
    rcases le_total U V with h1 | h1 <;> rcases le_total (max U V) Z with h2 | h2
    · rw [hMx, max_eq_right h2]; exact hbyZ Z 2 (by norm_num) (by norm_num) (by omega) (by omega)
    · rw [hMx, max_eq_left h2, max_eq_right h1]; exact hbyZ V 3 (by norm_num) (by norm_num) (by omega) (by omega)
    · rw [hMx, max_eq_right h2]; exact hbyZ Z 2 (by norm_num) (by norm_num) (by omega) (by omega)
    · rw [hMx, max_eq_left h2, max_eq_left h1]; exact hbyZ U 2 (by norm_num) (by norm_num) (by omega) (by omega)
  have hMK : Mx ^ 9 ≤ 2 ^ 9 * (Kz + 2 + E) ^ 10 := by
    rcases le_total U Z with h | h
    · rw [hKz, min_eq_left h]
      calc Mx ^ 9 ≤ (U + 2 + E) ^ 10 := hMU
        _ ≤ 2 ^ 9 * (U + 2 + E) ^ 10 := Nat.le_mul_of_pos_left _ (by norm_num)
    · rw [hKz, min_eq_right h]; exact hMZ
  have hKL : Kz ^ 9 ≤ (Lm + 2 + E) ^ 10 := by
    rcases le_total (min U Z) V with h | h
    · have : Lm = Kz := by rw [hLm, hKz]; omega
      rw [this]; exact pow_le_of_le (by omega) (by omega)
    · have hLV : Lm = V := by rw [hLm]; omega
      rw [hLV]
      have hx := hGb Kz (by omega)
      have hg : G P Kz ≤ V + 2 := (G_mono P (show Kz ≤ min (2 + U) (2 + Z) by omega)).trans cc |>.trans o4
      exact hx.trans (Nat.pow_le_pow_left (by omega) 10)
  have hLs : Lm ^ 9 ≤ (s + E) ^ 10 :=
    (hGb Lm (by omega)).trans (Nat.pow_le_pow_left (by
      have := G_mono P (show Lm ≤ min (min (2 + U) (3 + V)) (2 + Z) by omega); omega) 10)
  have hsK : K + E < s :=
    lt_of_lt_of_le hGx0 (G_mono P (show x0 ≤ min (min (2 + U) (3 + V)) (2 + Z) by omega))
  have hsL : s ≤ min (min (2 + U) (3 + V)) (2 + Z) + 1 := by
    rw [hs]; unfold G
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hW8M : (W8 + 2) ^ 9 ≤ 2 ^ 9 * (Mx + 2 + E) ^ 10 := by
    by_cases hWX : X0 + 2 ≤ W8
    · have hx := hGb W8 (by omega)
      calc (W8 + 2) ^ 9 ≤ (2 * W8) ^ 9 := Nat.pow_le_pow_left (by
              omega) 9
        _ = 2 ^ 9 * W8 ^ 9 := by rw [mul_pow]
        _ ≤ 2 ^ 9 * (Mx + 2 + E) ^ 10 :=
            Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_left (by omega) 10))
    · have := le_max_left (max U V) Z
      have := le_max_left U V
      exact (pow_le_of_le (show W8 + 2 ≤ Mx + 2 + E by omega) (by omega)).trans
        (Nat.le_mul_of_pos_left _ (by norm_num))
  -- the chain
  set Y := U + V + Z + W8 + 8 with hY
  set M1 := Mx + 2 + E with hM1
  set K1 := Kz + 2 + E with hK1
  set L1 := Lm + 2 + E with hL1
  have hsq : s ^ 2 ≤ C * Y := by
    have := sq_le_of_choose dd
    have h3 : s ^ 2 ≤ 3 * Y := by omega
    have hC3 : 3 ≤ C := by rw [hC]; norm_num
    exact h3.trans (Nat.mul_le_mul_right _ hC3)
  have hY : Y ^ 9 ≤ C * M1 ^ 10 := by
    set m4 := max (Mx + 2) (W8 + 2) with hm4
    have hYm : Y ≤ 4 * m4 := by
      have := le_max_left (Mx + 2) (W8 + 2)
      have := le_max_right (Mx + 2) (W8 + 2)
      have := le_max_left (max U V) Z
      have := le_max_right (max U V) Z
      have := le_max_left U V
      have := le_max_right U V
      omega
    have hm : m4 ^ 9 ≤ 2 ^ 9 * M1 ^ 10 := by
      rcases le_total (Mx + 2) (W8 + 2) with h | h
      · rw [hm4, max_eq_right h]; exact hW8M
      · rw [hm4, max_eq_left h]
        exact (pow_le_of_le (show Mx + 2 ≤ M1 by omega) (by omega)).trans
          (Nat.le_mul_of_pos_left _ (by norm_num))
    calc Y ^ 9 ≤ (4 * m4) ^ 9 := Nat.pow_le_pow_left hYm 9
      _ = 4 ^ 9 * m4 ^ 9 := by rw [mul_pow]
      _ ≤ 4 ^ 9 * (2 ^ 9 * M1 ^ 10) := Nat.mul_le_mul_left _ hm
      _ = 2 ^ 27 * M1 ^ 10 := by ring
      _ ≤ C * M1 ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
  have hMK1 : M1 ^ 9 ≤ C * K1 ^ 10 := by
    calc M1 ^ 9 ≤ (2 * Mx) ^ 9 := Nat.pow_le_pow_left (by
            have := le_max_right (max U V) Z
            omega) 9
      _ = 2 ^ 9 * Mx ^ 9 := by rw [mul_pow]
      _ ≤ 2 ^ 9 * (2 ^ 9 * K1 ^ 10) := Nat.mul_le_mul_left _ hMK
      _ = 2 ^ 18 * K1 ^ 10 := by ring
      _ ≤ C * K1 ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
  have hKL1 : K1 ^ 9 ≤ C * L1 ^ 10 := by
    calc K1 ^ 9 ≤ (2 * Kz) ^ 9 := Nat.pow_le_pow_left (by omega) 9
      _ = 2 ^ 9 * Kz ^ 9 := by rw [mul_pow]
      _ ≤ 2 ^ 9 * L1 ^ 10 := Nat.mul_le_mul_left _ hKL
      _ ≤ C * L1 ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
  have hLs1 : L1 ^ 9 ≤ C * s ^ 10 := by
    calc L1 ^ 9 ≤ (2 * Lm) ^ 9 := Nat.pow_le_pow_left (by omega) 9
      _ = 2 ^ 9 * Lm ^ 9 := by rw [mul_pow]
      _ ≤ 2 ^ 9 * (s + E) ^ 10 := Nat.mul_le_mul_left _ hLs
      _ ≤ 2 ^ 9 * (2 * s) ^ 10 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 10)
      _ = 2 ^ 19 * s ^ 10 := by rw [mul_pow, ← mul_assoc, ← pow_add]
      _ ≤ C * s ^ 10 := Nat.mul_le_mul_right _ (by rw [hC]; norm_num)
  have := chain4 hsq hY hMK1 hKL1 hLs1
  omega

theorem six_infinite_official : {n : ℕ | OMA.S_mo_376929.F n = 6}.Infinite := by
  rw [← FactorCounting.F_eq_official]
  exact six_infinite

end FactorCounting.Parent
