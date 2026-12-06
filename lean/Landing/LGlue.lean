import Mathlib

/-! # Glue lemma: real-arithmetic bounds for `M` and `M * Hr`

Pure inequality bookkeeping: from the bounds on `Bcb`, `HG`, `Q`, `Hr`, `M`
we derive polynomial-times-`u`-power bounds for `M` and `M * Hr`. -/

namespace FactorCounting.Final

lemma glue_one_le_m6 (a b c d e f : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (he : 1 ≤ e) (hf : 1 ≤ f) (i j k l m n : ℕ) :
    1 ≤ a ^ i * b ^ j * c ^ k * d ^ l * e ^ m * f ^ n :=
  one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le
          (one_le_mul_of_one_le_of_one_le (one_le_pow₀ ha) (one_le_pow₀ hb))
          (one_le_pow₀ hc)) (one_le_pow₀ hd)) (one_le_pow₀ he)) (one_le_pow₀ hf)

lemma glue_q9 (c u Q : ℝ) (hc : 1 ≤ c) (hu : 1 ≤ u) (hQ1 : 1 ≤ Q) (hQ : Q ≤ c * u) :
    Q ^ ((9 : ℝ) / 10) ≤ c * u ^ ((9 : ℝ) / 10) := by
  have h1 : Q ^ ((9 : ℝ) / 10) ≤ (c * u) ^ ((9 : ℝ) / 10) :=
    Real.rpow_le_rpow (by linarith) hQ (by norm_num)
  rw [Real.mul_rpow (by linarith) (by linarith)] at h1
  have h2 : c ^ ((9 : ℝ) / 10) ≤ c ^ (1 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hc (by norm_num)
  rw [Real.rpow_one] at h2
  have h3 : 0 ≤ u ^ ((9 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
  nlinarith

theorem glue (eT eR eL e2 e3 eh u Zs Bcb HG Q Hr M : ℝ)
    (heT : 1 ≤ eT) (heR : 1 ≤ eR) (heL : 1 ≤ eL) (he2 : 1 ≤ e2) (he3 : 1 ≤ e3) (heh : 1 ≤ eh)
    (hu : 1 ≤ u) (hZs : 0 ≤ Zs)
    (hB0 : 0 ≤ Bcb) (hB : Bcb ≤ 187 / 8 * eR * eL * u)
    (hHG0 : 0 ≤ HG) (hHG : HG ≤ Bcb * e2)
    (hQ1 : 1 ≤ Q) (hQ : Q ≤ 2 * (187 / 8 * eR * eL * u) * e3)
    (hHr0 : 0 ≤ Hr) (hHr : Hr ≤ 2 * (Q ^ ((9 : ℝ) / 10) * ((Bcb + Bcb) * Zs)) + 2 * eh)
    (hM0 : 0 ≤ M) (hM : M ≤ 16 * eT ^ 2 * HG * Hr) :
    M ≤ (16 * (187 / 8) * (4 * (187 / 4) * (187 / 8) * Zs + 2)) * (eT * eR * eL * e2 * e3 * eh) ^ 5 *
        u ^ ((29 : ℝ) / 10) ∧
    M * Hr ≤ (16 * (187 / 8) * (4 * (187 / 4) * (187 / 8) * Zs + 2) ^ 2) * (eT * eR * eL * e2 * e3 * eh) ^ 10 *
        u ^ ((48 : ℝ) / 10) := by
  have hu0 : 0 < u := by linarith
  set P := eT * eR * eL * e2 * e3 * eh with hP
  set CH := 4 * (187 / 4) * (187 / 8) * Zs + 2 with hCH
  have hCH0 : 0 ≤ CH := by rw [hCH]; positivity
  set v9 := u ^ ((9 : ℝ) / 10) with hv9
  set v19 := u ^ ((19 : ℝ) / 10) with hv19
  set v29 := u ^ ((29 : ℝ) / 10) with hv29
  have e19 : v19 = v9 * u := by
    rw [hv19, hv9, show (19 : ℝ) / 10 = 9 / 10 + 1 by norm_num, Real.rpow_add hu0, Real.rpow_one]
  have e29 : v29 = v19 * u := by
    rw [hv29, hv19, show (29 : ℝ) / 10 = 19 / 10 + 1 by norm_num, Real.rpow_add hu0,
      Real.rpow_one]
  have e48 : u ^ ((48 : ℝ) / 10) = v29 * v19 := by
    rw [hv29, hv19, ← Real.rpow_add hu0]; norm_num
  have hv9_0 : 0 ≤ v9 := Real.rpow_nonneg hu0.le _
  have hv19_1 : 1 ≤ v19 := Real.one_le_rpow hu (by norm_num)
  have hv29_0 : 0 ≤ v29 := Real.rpow_nonneg hu0.le _
  -- Q^(9/10)
  set c := 187 / 4 * eR * eL * e3 with hc
  have hc1 : 1 ≤ c := by
    have := glue_one_le_m6 eR eL e3 1 1 1 heR heL he3 le_rfl le_rfl le_rfl 1 1 1 0 0 0
    simp only [pow_one, pow_zero, mul_one] at this
    rw [hc]; nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ eR) (by linarith : (0:ℝ) ≤ eL))
      (by linarith : (0:ℝ) ≤ e3)]
  have hq9 : Q ^ ((9 : ℝ) / 10) ≤ c * v9 :=
    glue_q9 c u Q hc1 hu hQ1 (by rw [hc]; linarith)
  have hq9_0 : 0 ≤ Q ^ ((9 : ℝ) / 10) := Real.rpow_nonneg (by linarith) _
  -- Hr
  set W := eR ^ 2 * eL ^ 2 * e3 with hW
  have hW1 : 1 ≤ W := by
    have := glue_one_le_m6 eR eL e3 1 1 1 heR heL he3 le_rfl le_rfl le_rfl 2 2 1 0 0 0
    simpa [hW] using this
  have hHr1 : Hr ≤ 4 * (187 / 4) * (187 / 8) * Zs * W * v19 + 2 * eh := by
    have h1 : Q ^ ((9 : ℝ) / 10) * ((Bcb + Bcb) * Zs) ≤
        (c * v9) * ((2 * (187 / 8 * eR * eL * u)) * Zs) :=
      mul_le_mul hq9 (mul_le_mul_of_nonneg_right (by linarith) hZs)
        (mul_nonneg (by linarith) hZs) (hq9_0.trans hq9)
    have h2 : (c * v9) * ((2 * (187 / 8 * eR * eL * u)) * Zs) =
        2 * (187 / 4) * (187 / 8) * Zs * W * v19 := by
      rw [e19, hc, hW]; ring
    linarith
  have hHr2 : Hr ≤ CH * (W * eh) * v19 := by
    have hK : 0 ≤ 4 * (187 / 4) * (187 / 8) * Zs * W * v19 := by
      have : (0:ℝ) ≤ 4 * (187 / 4) * (187 / 8) * Zs := by positivity
      exact mul_nonneg (mul_nonneg this (by linarith)) (by linarith)
    have f1 : 4 * (187 / 4) * (187 / 8) * Zs * W * v19 ≤
        4 * (187 / 4) * (187 / 8) * Zs * W * v19 * eh := le_mul_of_one_le_right hK heh
    have f2 : eh ≤ eh * (W * v19) :=
      le_mul_of_one_le_right (by linarith) (one_le_mul_of_one_le_of_one_le hW1 hv19_1)
    have : CH * (W * eh) * v19 =
        4 * (187 / 4) * (187 / 8) * Zs * W * v19 * eh + 2 * (eh * (W * v19)) := by
      rw [hCH]; ring
    linarith
  have hWeh : W * eh ≤ P ^ 5 := by
    have hco := glue_one_le_m6 eT eR eL e2 e3 eh heT heR heL he2 he3 heh 5 3 3 5 4 4
    have hm : 0 ≤ W * eh := by nlinarith
    have : P ^ 5 = (W * eh) * (eT ^ 5 * eR ^ 3 * eL ^ 3 * e2 ^ 5 * e3 ^ 4 * eh ^ 4) := by
      rw [hP, hW]; ring
    rw [this]; exact le_mul_of_one_le_right hm hco
  have hHr3 : Hr ≤ CH * P ^ 5 * v19 :=
    hHr2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWeh hCH0) (by linarith))
  -- M
  have hM1 : M ≤ 16 * eT ^ 2 * ((187 / 8 * eR * eL * u) * e2) * (CH * (W * eh) * v19) := by
    have hHGb : HG ≤ (187 / 8 * eR * eL * u) * e2 :=
      hHG.trans (mul_le_mul_of_nonneg_right hB (by linarith))
    have h16 : (0:ℝ) ≤ 16 * eT ^ 2 := by positivity
    refine hM.trans (mul_le_mul (mul_le_mul_of_nonneg_left hHGb h16) hHr2 hHr0 ?_)
    exact mul_nonneg h16 (by positivity)
  have hmono : eT ^ 2 * eR ^ 3 * eL ^ 3 * e2 * e3 * eh ≤ P ^ 5 := by
    have hco := glue_one_le_m6 eT eR eL e2 e3 eh heT heR heL he2 he3 heh 3 2 2 4 4 4
    have hm := glue_one_le_m6 eT eR eL e2 e3 eh heT heR heL he2 he3 heh 2 3 3 1 1 1
    simp only [pow_one] at hm
    have : P ^ 5 = (eT ^ 2 * eR ^ 3 * eL ^ 3 * e2 * e3 * eh) *
        (eT ^ 3 * eR ^ 2 * eL ^ 2 * e2 ^ 4 * e3 ^ 4 * eh ^ 4) := by
      rw [hP]; ring
    rw [this]; exact le_mul_of_one_le_right (by linarith) hco
  have hM2 : M ≤ 16 * (187 / 8) * CH * P ^ 5 * v29 := by
    have h : 16 * eT ^ 2 * ((187 / 8 * eR * eL * u) * e2) * (CH * (W * eh) * v19) =
        (16 * (187 / 8) * CH * v29) * (eT ^ 2 * eR ^ 3 * eL ^ 3 * e2 * e3 * eh) := by
      rw [e29, hW]; ring
    have hk : 0 ≤ 16 * (187 / 8) * CH * v29 := by positivity
    have := mul_le_mul_of_nonneg_left hmono hk
    rw [h] at hM1
    linarith
  refine ⟨hM2, ?_⟩
  have hprod := mul_le_mul hM2 hHr3 hHr0 (hM0.trans hM2)
  rw [e48]
  have : 16 * (187 / 8) * CH * P ^ 5 * v29 * (CH * P ^ 5 * v19) =
      16 * (187 / 8) * CH ^ 2 * P ^ 10 * (v29 * v19) := by ring
  linarith

end FactorCounting.Final
