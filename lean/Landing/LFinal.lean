import Landing.LTails
import Landing.LAsym
import Landing.LEnd
import Landing.LGlue
import Landing.LFive

/-!
# 5 occurs infinitely often in A384336 (note 13)

The assembly (note 13, §§6.4, 7, 8): under `h5 : ¬ {i | A i = 5}.Infinite`,
* the return lemma (`Return.max_bound`) with `G = {Ω ≤ K5 N}`, `T = Tb N`;
* the low-rank mass (`HG_le`), the transfer (`transfer`), the crossing estimate with `K₀ = Kc (N + 2)`;
* the explicit bounds `Bc M K₀ ≤ Bcb N` for `M ≤ N + 2`;
* `glue` and the asymptotics (`LAsym`, `abstract_end`)
give `64 · A j ≤ (C N 3)³` for `j ≤ N` and all large `N`, which contradicts `five_of_max_bound`.

**`five_infinite : {i : ℕ | A i = 5}.Infinite`**, for the official A384336 sequence
`OMA.S_oeis_a384336.a` (0-based).
-/

namespace FactorCounting.Final

open Finset Filter FactorCounting.Adjoin FactorCounting.Return FactorCounting.Cross

local notation3 "A" => OMA.S_oeis_a384336.a

/-! ## Monotonicity helpers -/

theorem ell_mono {M N : ℕ} (h : M ≤ N) : ell M ≤ ell N := Nat.log_mono_right h
theorem ell2_mono {M N : ℕ} (h : M ≤ N) : ell2 M ≤ ell2 N := Nat.log_mono_right (by have := ell_mono h; omega)
theorem Kc_mono {M N : ℕ} (h : M ≤ N) : Kc M ≤ Kc N := by unfold Kc; have := ell2_mono h; omega
theorem RN_mono {M N : ℕ} (h : M ≤ N) : RN M ≤ RN N := by
  unfold RN; have : Nat.log 2 (3 * M + 10) ≤ Nat.log 2 (3 * N + 10) := Nat.log_mono_right (by omega); omega
theorem zN_mono {M N : ℕ} (h : M ≤ N) : zN M ≤ zN N := by
  unfold zN; have : Nat.log 2 (RN M) ≤ Nat.log 2 (RN N) := Nat.log_mono_right (RN_mono h); omega

theorem C_shift (N k v : ℕ) : C (N + k) v ≤ C N v + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have := C_succ (N + k) v
    rw [show N + (k + 1) = N + k + 1 by omega]
    split_ifs at this <;> omega

theorem Lam_ge_one (c k : ℕ) : 1 ≤ Lam c k := by
  have := Lam_mono c (Nat.zero_le k); simp only [Lam] at this; omega

theorem geom_le (a : ℝ) (ha : 0 ≤ a) (K : ℕ) :
    ∑ r ∈ range (K + 1), a ^ r ≤ ((K : ℝ) + 1) * (a + 1) ^ K := by
  calc ∑ r ∈ range (K + 1), a ^ r ≤ ∑ _r ∈ range (K + 1), (a + 1) ^ K := by
        apply sum_le_sum
        intro r hr
        have hr' : r ≤ K := by have := mem_range.mp hr; omega
        calc a ^ r ≤ (a + 1) ^ r := pow_le_pow_left₀ ha (by linarith) r
          _ ≤ (a + 1) ^ K := pow_le_pow_right₀ (by linarith) hr'
    _ = ((K : ℝ) + 1) * (a + 1) ^ K := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

theorem Sb_ge (N : ℕ) : 9 / 2 ≤ Sb N := by
  unfold Sb
  have : 0 ≤ Real.log ((ell N : ℝ) + 1) := Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) (ell N); linarith)
  linarith

theorem S_succ_le (N : ℕ) : ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p ≤ Sb N + 4 := by
  refine (S_le_Sb (le_refl (N + 1))).trans ?_
  unfold Sb
  have h1 : ell (N + 1) ≤ ell N + 1 := by
    unfold ell
    rcases Nat.eq_zero_or_pos N with h0 | hpos
    · subst h0; simp
    · have := Nat.log_mono_right (b := 2) (show N + 1 ≤ N * 2 by omega)
      rw [Nat.log_mul_base (by norm_num) (by omega)] at this
      omega
  have h2 : ((ell (N + 1) : ℕ) : ℝ) + 1 ≤ 2 * ((ell N : ℝ) + 1) := by
    have : (ell (N + 1) : ℝ) ≤ ell N + 1 := by exact_mod_cast h1
    have : (0 : ℝ) ≤ ell N := Nat.cast_nonneg _
    linarith
  have h3 : Real.log ((ell (N + 1) : ℝ) + 1) ≤ Real.log 2 + Real.log ((ell N : ℝ) + 1) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) h2
  have h4 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  linarith

section W2

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

/-- `Λ N = Lam c (Kc (N+4)) ^ zN (N+4)`. -/
noncomputable def Lmb (c N : ℕ) : ℝ := (Lam c (Kc (N + 4)) : ℝ) ^ ((zN (N + 4) : ℕ) : ℝ)

omit h5 in
theorem Lmb_ge_one (c N : ℕ) : 1 ≤ Lmb c N := by
  unfold Lmb
  exact Real.one_le_rpow (Nat.one_le_cast.mpr (Lam_ge_one c _)) (by positivity)

/-- `Bc M (Kc (N + 2)) ≤ (17/8)(3 + 4 (1 + RN (N+4) (U + 8)) Λ)` for `M ≤ N + 2`. -/
theorem Bc_le : ∃ c, ∀ N M, M ≤ N + 2 →
    Bc M (Kc (N + 2)) ≤ 17 / 8 * (3 + 4 * (1 + (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8)) * Lmb c N) := by
  obtain ⟨c, hc⟩ := Gcount_le h5
  refine ⟨c, fun N M hM => ?_⟩
  have hG := hc M (Kc (N + 2))
  have hA := AN_le_uncond (M + 2) (Lam c (Kc (N + 2)))
  -- the coefficient
  have ha : ((1 + RN (M + 2) * (C (M + 2 + 2) 3 + 2) : ℕ) : ℝ) ≤ 1 + (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8) := by
    have h1 : RN (M + 2) ≤ RN (N + 4) := RN_mono (by omega)
    have h2 : C (M + 2 + 2) 3 ≤ C N 3 + 6 := by
      have := C_shift N 6 3
      have := C_mono 3 (show M + 2 + 2 ≤ N + 6 by omega)
      omega
    have : 1 + RN (M + 2) * (C (M + 2 + 2) 3 + 2) ≤ 1 + RN (N + 4) * (C N 3 + 8) := by
      have := Nat.mul_le_mul h1 (show C (M + 2 + 2) 3 + 2 ≤ C N 3 + 8 by omega); omega
    have hc : ((1 + RN (M + 2) * (C (M + 2 + 2) 3 + 2) : ℕ) : ℝ) ≤ ((1 + RN (N + 4) * (C N 3 + 8) : ℕ) : ℝ) :=
      Nat.cast_le.mpr this
    push_cast at hc ⊢
    linarith
  -- the power
  have hp : ((Lam c (Kc (N + 2)) : ℕ) : ℝ) ^ ((zN (M + 2) : ℕ) : ℝ) ≤ Lmb c N := by
    unfold Lmb
    have hb1 : (1 : ℝ) ≤ (Lam c (Kc (N + 2)) : ℝ) := Nat.one_le_cast.mpr (Lam_ge_one c _)
    have hb2 : ((Lam c (Kc (N + 2)) : ℕ) : ℝ) ≤ (Lam c (Kc (N + 4)) : ℝ) :=
      Nat.cast_le.mpr (Lam_mono c (Kc_mono (by omega)))
    have hz : ((zN (M + 2) : ℕ) : ℝ) ≤ ((zN (N + 4) : ℕ) : ℝ) := Nat.cast_le.mpr (zN_mono (by omega))
    calc ((Lam c (Kc (N + 2)) : ℕ) : ℝ) ^ ((zN (M + 2) : ℕ) : ℝ)
        ≤ ((Lam c (Kc (N + 2)) : ℕ) : ℝ) ^ ((zN (N + 4) : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le hb1 hz
      _ ≤ (Lam c (Kc (N + 4)) : ℝ) ^ ((zN (N + 4) : ℕ) : ℝ) :=
          Real.rpow_le_rpow (le_trans zero_le_one hb1) hb2 (Nat.cast_nonneg _)
  have hG' : (Gcount M (Kc (N + 2)) : ℝ) ≤ 1 + 4 * (1 + (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8)) * Lmb c N := by
    have hGr : (Gcount M (Kc (N + 2)) : ℝ) ≤ ((1 + AN (M + 2) (Lam c (Kc (N + 2))) : ℕ) : ℝ) :=
      Nat.cast_le.mpr hG
    rw [Nat.cast_add, Nat.cast_one] at hGr
    have hp0 : (0 : ℝ) ≤ ((Lam c (Kc (N + 2)) : ℕ) : ℝ) ^ ((zN (M + 2) : ℕ) : ℝ) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hR0 : (0 : ℝ) ≤ 1 + (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8) := by
      have : (0 : ℝ) ≤ (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8) :=
        mul_nonneg (Nat.cast_nonneg _) (by linarith [Nat.cast_nonneg (α := ℝ) (C N 3)])
      linarith
    have := mul_le_mul ha hp hp0 hR0
    linarith
  unfold Bc
  linarith

omit h5 in
theorem J_exists (N : ℕ) : ∃ x J, C N x = J ∧ ∀ v, C N v ≤ J := by
  obtain ⟨x, _, hx⟩ := exists_max_image (range (N + 2)) (fun v => C N v) ⟨0, by simp⟩
  refine ⟨x, C N x, rfl, fun v => ?_⟩
  by_cases hv : v < N + 2
  · exact hx v (mem_range.mpr hv)
  · have : C N v = 0 := by
      unfold C; rw [card_eq_zero, filter_eq_empty_iff]
      intro j hj h; have := A_le j; simp only [mem_range] at hj; omega
    omega

/-- The maximum up to `N`. -/
def Mx (N : ℕ) : ℕ := (range (N + 1)).sup A

omit h5 in
theorem A_le_Mx {N j : ℕ} (hj : j ≤ N) : A j ≤ Mx N := le_sup (f := A) (mem_range.mpr (by omega))

omit h5 in
theorem boot (N : ℕ) : (N : ℝ) + 1 ≤ (Mx N : ℝ) * Hr N := by
  rw [← Hr_eq]
  unfold H
  push_cast
  rw [mul_sum]
  calc (N : ℝ) + 1 = ∑ _j ∈ range (N + 1), (1 : ℝ) := by rw [sum_const, card_range]; push_cast; ring
    _ ≤ ∑ j ∈ range (N + 1), (Mx N : ℝ) * (1 / (A j : ℝ)) := by
        apply sum_le_sum
        intro j hj
        have hpos : (0 : ℝ) < A j := by exact_mod_cast FactorCounting.Occupancy.A_pos j
        have hle : (A j : ℝ) ≤ Mx N := by exact_mod_cast A_le_Mx (by have := mem_range.mp hj; omega)
        rw [mul_one_div, le_div_iff₀ hpos, one_mul]; exact hle

/-! ## The bounds at one horizon -/

noncomputable def e2 (N : ℕ) : ℝ := ((K5 N : ℝ) + 1) * ((289 / 36 : ℝ) * Sb N + 1) ^ (K5 N)
noncomputable def e3 (N : ℕ) : ℝ := (17 / 2 : ℝ) ^ (Kx N) * ((Kx N).factorial : ℝ)
noncomputable def PP (c N : ℕ) : ℝ := (Tb N : ℝ) * (RN (N + 4) : ℝ) * Lmb c N * e2 N * e3 N * hN N
noncomputable def CH : ℝ := 4 * (187 / 4) * (187 / 8) * Zs + 2

omit h5 in
theorem Tb_ge_one (N : ℕ) : 1 ≤ Tb N := by
  unfold Tb; exact Nat.one_le_iff_ne_zero.mpr (by positivity)

omit h5 in
theorem e2_ge_one (N : ℕ) : 1 ≤ e2 N := by
  unfold e2
  have h1 : (1 : ℝ) ≤ (K5 N : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) (K5 N); linarith
  have h2 : (1 : ℝ) ≤ ((289 / 36 : ℝ) * Sb N + 1) ^ (K5 N) := by
    apply one_le_pow₀; have := Sb_ge N; nlinarith
  nlinarith

omit h5 in
theorem e3_ge_one (N : ℕ) : 1 ≤ e3 N := by
  unfold e3
  have h1 : (1 : ℝ) ≤ (17 / 2 : ℝ) ^ (Kx N) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ ((Kx N).factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  nlinarith

omit h5 in
theorem hN_ge_one (N : ℕ) : 1 ≤ hN N := by
  unfold hN
  have : (1 : ℝ) / ((1 : ℕ) : ℝ) ≤ ∑ x ∈ Icc 1 (N + 1), (1 : ℝ) / x :=
    single_le_sum (f := fun x : ℕ => (1 : ℝ) / x) (fun x _ => by positivity) (by simp)
  simpa using this

omit h5 in
theorem C3_tendsto : Tendsto (fun N => C N 3) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨sA (b + 3), fun N hN => ?_⟩
  have h := C_three_sA (show 3 ≤ b + 3 by omega)
  have := C_mono 3 hN
  omega

set_option maxHeartbeats 4000000 in
theorem bounds_at : ∃ c, ∀ N, 16 ≤ N →
    (Mx N : ℝ) ≤ (16 * (187 / 8) * CH) * PP c N ^ 5 * ((C N 3 : ℝ) + 8) ^ ((29 : ℝ) / 10) ∧
    (Mx N : ℝ) * Hr N ≤ (16 * (187 / 8) * CH ^ 2) * PP c N ^ 10 * ((C N 3 : ℝ) + 8) ^ ((48 : ℝ) / 10) := by
  classical
  obtain ⟨c, hBc⟩ := Bc_le h5
  refine ⟨c, fun N hN16 => ?_⟩
  -- notation
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (C N 3 : ℝ) + 8 := ⟨_, rfl⟩
  obtain ⟨Bcb, hBcb⟩ : ∃ Bcb : ℝ, Bcb = 17 / 8 * (3 + 4 * (1 + (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8)) * Lmb c N) :=
    ⟨_, rfl⟩
  have hu1 : 1 ≤ u := by rw [hu]; have := Nat.cast_nonneg (α := ℝ) (C N 3); linarith
  have heR : (1 : ℝ) ≤ (RN (N + 4) : ℝ) := Nat.one_le_cast.mpr (RN_ge_one _)
  have heL := Lmb_ge_one c N
  have heT : (1 : ℝ) ≤ (Tb N : ℝ) := Nat.one_le_cast.mpr (Tb_ge_one N)
  have he2 := e2_ge_one N
  have he3 := e3_ge_one N
  have heh := hN_ge_one N
  have hB0 : 0 ≤ Bcb := by
    rw [hBcb]
    have h1 : (0 : ℝ) ≤ (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8) := by positivity
    have h2 : (0 : ℝ) ≤ Lmb c N := by linarith
    positivity
  have hB : Bcb ≤ 187 / 8 * (RN (N + 4) : ℝ) * Lmb c N * u := by
    rw [hBcb, ← hu]
    have h1 : (3 : ℝ) ≤ 3 * ((RN (N + 4) : ℝ) * Lmb c N * u) := by
      have : (1 : ℝ) ≤ (RN (N + 4) : ℝ) * Lmb c N * u := by
        have := one_le_mul_of_one_le_of_one_le heR heL
        exact one_le_mul_of_one_le_of_one_le this hu1
      linarith
    have h2 : 4 * (1 + (RN (N + 4) : ℝ) * u) * Lmb c N ≤ 8 * ((RN (N + 4) : ℝ) * Lmb c N * u) := by
      have : (1 : ℝ) ≤ (RN (N + 4) : ℝ) * u := one_le_mul_of_one_le_of_one_le heR hu1
      have hL0 : (0 : ℝ) ≤ Lmb c N := by linarith
      nlinarith
    linarith
  -- tails
  set K₀ := Kc (N + 2) with hK₀
  have ht2 : Tail (N + 2) K₀ (1 / 34) := Tail_of_eps (eps_Kc (N + 2))
  have ht1 : Tail (N + 1) K₀ (1 / 34) := Tail_mono (by omega) ht2
  have ht0 : Tail N K₀ (1 / 34) := Tail_mono (by omega) ht2
  have hBcN : Bc N K₀ ≤ Bcb := by rw [hBcb]; exact hBc N N (by omega)
  have hBcN1 : Bc (N + 1) K₀ ≤ Bcb := by rw [hBcb]; exact hBc N (N + 1) (by omega)
  have hBcN2 : Bc (N + 2) K₀ ≤ Bcb := by rw [hBcb]; exact hBc N (N + 2) (by omega)
  -- the low-rank mass
  set G : ℕ → Prop := fun n => n.primeFactorsList.length ≤ K5 N with hGdef
  have hHG := HG_le (K := K5 N) ht0
  have hHG0 : (0 : ℝ) ≤ ((HG N G : ℚ) : ℝ) := by exact_mod_cast HG_nonneg N G
  have hHGb : ((HG N G : ℚ) : ℝ) ≤ Bcb * e2 N := by
    have hS := S_succ_le N
    have hSb := Sb_ge N
    have hS0 : (0 : ℝ) ≤ ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p := by positivity
    have hq : (17 / 4 : ℝ) * ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p ≤ (289 / 36) * Sb N := by
      have := mul_le_mul_of_nonneg_left hS (by norm_num : (0 : ℝ) ≤ 17 / 4)
      linarith
    have hg := geom_le ((17 / 4 : ℝ) * ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) (by positivity) (K5 N)
    have hg2 : ((K5 N : ℝ) + 1) * ((17 / 4 : ℝ) * ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p + 1) ^ (K5 N) ≤ e2 N := by
      unfold e2
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by linarith) _
    have hBc0 := Bc_nonneg N K₀
    calc ((HG N G : ℚ) : ℝ) ≤ Bc N K₀ * ∑ r ∈ range (K5 N + 1),
          ((17 / 4 : ℝ) * ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) ^ r := hHG
      _ ≤ Bcb * e2 N := by
          apply mul_le_mul hBcN (hg.trans hg2)
            (sum_nonneg (fun r _ => pow_nonneg (mul_nonneg (by norm_num) hS0) r)) hB0
  -- the transfer
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = ⌈Bcb * e3 N⌉₊ := ⟨_, rfl⟩
  have hBe : 1 ≤ Bcb * e3 N := by
    have : (1 : ℝ) ≤ Bcb := by
      rw [hBcb]
      have hL0 : (0 : ℝ) ≤ Lmb c N := by linarith
      have : (0 : ℝ) ≤ 4 * (1 + (RN (N + 4) : ℝ) * ((C N 3 : ℝ) + 8)) * Lmb c N := by positivity
      linarith
    nlinarith
  have hQ1 : 1 ≤ Q := by rw [hQdef]; exact Nat.one_le_iff_ne_zero.mpr (by
    intro h; rw [Nat.ceil_eq_zero] at h; linarith)
  have hQr : (Q : ℝ) ≤ 2 * (187 / 8 * (RN (N + 4) : ℝ) * Lmb c N * u) * e3 N := by
    have h1 : (Q : ℝ) < Bcb * e3 N + 1 := by rw [hQdef]; exact Nat.ceil_lt_add_one (by linarith)
    have h2 : Bcb * e3 N ≤ 187 / 8 * (RN (N + 4) : ℝ) * Lmb c N * u * e3 N :=
      mul_le_mul_of_nonneg_right hB (by linarith)
    linarith
  have hεK := eps_Kx N
  have hhN := hN_le N
  have hε0 := eps_nonneg N (Kx N)
  have hl1 : (1 : ℝ) ≤ 2 * ((ell N : ℝ) + 1) := by have := Nat.cast_nonneg (α := ℝ) (ell N); linarith
  have hε4 : eps N (Kx N) ≤ 1 / 4 := by nlinarith
  have hεh : eps N (Kx N) * hN N ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_left hhN hε0; linarith
  have hQF : ∀ y, 1 ≤ y → y.primeFactorsList.length ≤ Kx N → Return.F (N + 1) y ≤ Q := by
    intro y hy hK
    have h := F_lowrank ht1 hy hK
    have h2 : (Return.F (N + 1) y : ℝ) ≤ Bcb * e3 N := by
      refine h.trans ?_
      unfold e3
      have : (2 : ℝ) ^ (Kx N) * ((17 / 4 : ℝ) ^ (Kx N) * ((Kx N).factorial : ℝ)) =
          (17 / 2 : ℝ) ^ (Kx N) * ((Kx N).factorial : ℝ) := by
        rw [← mul_assoc, ← mul_pow, show (2 : ℝ) * (17 / 4) = 17 / 2 by norm_num]
      rw [this]
      exact mul_le_mul_of_nonneg_right hBcN1 (by positivity)
    have h3 : (Return.F (N + 1) y : ℝ) ≤ (Q : ℝ) := h2.trans (by rw [hQdef]; exact Nat.le_ceil _)
    exact_mod_cast h3
  have htr := transfer hQ1 hε0 hε4 hεh (Tail_of_eps le_rfl) ht0 ht2 hQF
  have hHr0 : 0 ≤ Hr N := by unfold Hr; positivity
  have hHrb : Hr N ≤ 2 * ((Q : ℝ) ^ ((9 : ℝ) / 10) * ((Bcb + Bcb) * Zs)) + 2 * hN N := by
    have hZ := Zs_nonneg
    have hq : (0 : ℝ) ≤ (Q : ℝ) ^ ((9 : ℝ) / 10) := by positivity
    have : (Bc N K₀ + Bc (N + 2) K₀) * Zs ≤ (Bcb + Bcb) * Zs :=
      mul_le_mul_of_nonneg_right (by linarith) hZ
    have := mul_le_mul_of_nonneg_left this hq
    linarith
  -- the return lemma
  obtain ⟨x, J, hx, hJ⟩ := J_exists N
  have hdc : DivClosed G := by
    intro a b hab hb hGb
    exact (Omega_le_of_dvd hab (by omega)).trans hGb
  have hG1 : G 1 := by simp [hGdef]
  have hτ : ∀ j, j ≤ N → (A j).divisors.card ≤ Tb N :=
    fun j hj => tau_le_Tb (FactorCounting.Occupancy.A_pos j) (A_le_N (by omega) hj)
  have hbG : ∀ X, X ≤ N → 4 * Tb N * bG G X ≤ X := by
    intro X hX
    have he : bG G X = ((Icc 1 X).filter (fun v => K5 N < v.primeFactorsList.length)).card := by
      unfold bG
      rw [show Ioc 0 X = Icc 1 X from rfl]
      congr 1
      apply filter_congr
      intro v _
      simp only [hGdef]
      omega
    have ht := tail_eps N (K5 N) X hX
    have h4 := eps_K5 N
    rw [he]
    have hX0 : (0 : ℝ) ≤ X := Nat.cast_nonneg _
    have : (4 * Tb N * ((Icc 1 X).filter (fun v => K5 N < v.primeFactorsList.length)).card : ℝ) ≤ X := by
      have hT0 : (0 : ℝ) ≤ 4 * (Tb N : ℝ) := by positivity
      calc (4 * Tb N * ((Icc 1 X).filter (fun v => K5 N < v.primeFactorsList.length)).card : ℝ)
          = 4 * (Tb N : ℝ) * ((((Icc 1 X).filter (fun v => K5 N < v.primeFactorsList.length)).card : ℕ) : ℝ) := by
            push_cast; ring
        _ ≤ 4 * (Tb N : ℝ) * (eps N (K5 N) * X) := mul_le_mul_of_nonneg_left ht hT0
        _ = (4 * (Tb N : ℝ) * eps N (K5 N)) * X := by ring
        _ ≤ 1 * X := mul_le_mul_of_nonneg_right h4 hX0
        _ = X := one_mul _
    exact_mod_cast this
  have hmb := max_bound N (Tb N) J x G hdc hG1 (by omega) hJ hx hτ hbG
  have hMx : (Mx N : ℝ) ≤ 16 * (Tb N : ℝ) ^ 2 * ((HG N G : ℚ) : ℝ) * Hr N := by
    rw [← Hr_eq]
    have : Mx N ≤ ⌊16 * (Tb N : ℚ) ^ 2 * HG N G * H N⌋₊ := by
      unfold Mx
      apply Finset.sup_le
      intro j hj
      exact Nat.le_floor (hmb j (by have := mem_range.mp hj; omega))
    have h2 : ((Mx N : ℕ) : ℚ) ≤ 16 * (Tb N : ℚ) ^ 2 * HG N G * H N :=
      (Nat.cast_le.mpr this).trans (Nat.floor_le (by
        have := HG_nonneg N G
        have : (0 : ℚ) ≤ H N := by unfold H; positivity
        positivity))
    have h3 : (((Mx N : ℕ) : ℚ) : ℝ) ≤ ((16 * (Tb N : ℚ) ^ 2 * HG N G * H N : ℚ) : ℝ) := by exact_mod_cast h2
    push_cast at h3
    exact h3
  have hM0 : (0 : ℝ) ≤ (Mx N : ℝ) := Nat.cast_nonneg _
  have hg := glue (Tb N : ℝ) (RN (N + 4) : ℝ) (Lmb c N) (e2 N) (e3 N) (hN N) u Zs Bcb ((HG N G : ℚ) : ℝ)
    (Q : ℝ) (Hr N) (Mx N : ℝ) heT heR heL he2 he3 heh hu1 Zs_nonneg hB0 hB hHG0 hHGb
    (by exact_mod_cast hQ1) hQr hHr0 hHrb hM0 hMx
  unfold PP CH
  rw [← hu]
  exact hg

end W2

theorem PP_small (c : ℕ) : Small (PP c) := by
  have h1 : Small (fun N => (Tb N : ℝ)) := fun δ hδ => Tb_small δ hδ
  have h2 : Small (fun N => (RN (N + 4) : ℝ)) := fun δ hδ => RN_small δ hδ 4
  have h3 : Small (fun N => Lmb c N) := fun δ hδ => by
    have := Lam_small δ hδ c 4; unfold Lmb; exact this
  have h4 : Small e2 := fun δ hδ => by
    have := lowrank_small δ hδ (289 / 36) (by norm_num); unfold e2; exact this
  have h5' : Small e3 := fun δ hδ => by
    have := Kx_small δ hδ 0; unfold e3; exact this
  have h6 : Small hN := by
    refine Small.mono (fun δ hδ => log_small δ hδ) (Eventually.of_forall fun N => ?_)
    rw [hN_eq_harmonic]
    have := harmonic_le_one_add_log (N + 1)
    push_cast at this ⊢
    exact this
  have n1 : ∀ N, 0 ≤ (Tb N : ℝ) := fun N => Nat.cast_nonneg _
  have n2 : ∀ N, 0 ≤ (RN (N + 4) : ℝ) := fun N => Nat.cast_nonneg _
  have n3 : ∀ N, 0 ≤ Lmb c N := fun N => le_trans zero_le_one (Lmb_ge_one c N)
  have n4 : ∀ N, 0 ≤ e2 N := fun N => le_trans zero_le_one (e2_ge_one N)
  have n5 : ∀ N, 0 ≤ e3 N := fun N => le_trans zero_le_one (e3_ge_one N)
  have n6 : ∀ N, 0 ≤ hN N := fun N => le_trans zero_le_one (hN_ge_one N)
  have s12 := Small.mul h1 h2 n1 n2
  have s123 := Small.mul s12 h3 (fun N => mul_nonneg (n1 N) (n2 N)) n3
  have s1234 := Small.mul s123 h4 (fun N => mul_nonneg (mul_nonneg (n1 N) (n2 N)) (n3 N)) n4
  have s12345 := Small.mul s1234 h5' (fun N => mul_nonneg (mul_nonneg (mul_nonneg (n1 N) (n2 N)) (n3 N)) (n4 N)) n5
  have s := Small.mul s12345 h6
    (fun N => mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (n1 N) (n2 N)) (n3 N)) (n4 N)) (n5 N)) n6
  exact s

theorem PP_ge_one (c N : ℕ) : 1 ≤ PP c N := by
  unfold PP
  have heT : (1 : ℝ) ≤ (Tb N : ℝ) := Nat.one_le_cast.mpr (Tb_ge_one N)
  have heR : (1 : ℝ) ≤ (RN (N + 4) : ℝ) := Nat.one_le_cast.mpr (RN_ge_one _)
  have := one_le_mul_of_one_le_of_one_le heT heR
  have := one_le_mul_of_one_le_of_one_le this (Lmb_ge_one c N)
  have := one_le_mul_of_one_le_of_one_le this (e2_ge_one N)
  have := one_le_mul_of_one_le_of_one_le this (e3_ge_one N)
  exact one_le_mul_of_one_le_of_one_le this (hN_ge_one N)

theorem CH_nonneg : 0 ≤ CH := by unfold CH; have := Zs_nonneg; positivity

/-- **The analytic input of the ending** (note 13, §7): under `h5`, `64 · A j ≤ (C N 3)³` for `j ≤ N` and all
large `N`. -/
theorem hM_of_h5 (h5 : ¬ {i : ℕ | A i = 5}.Infinite) :
    ∃ N₀, ∀ N, N₀ ≤ N → ∀ j, j ≤ N → 64 * A j ≤ C N 3 ^ 3 := by
  obtain ⟨c, hb⟩ := bounds_at h5
  have hE : Small (fun N => PP c N ^ 10) := Small.pow (PP_small c) (fun N => le_trans zero_le_one (PP_ge_one c N)) 10
  have hE1 : ∀ N, 1 ≤ PP c N ^ 10 := fun N => one_le_pow₀ (PP_ge_one c N)
  have hC₂ : (0 : ℝ) ≤ 16 * (187 / 8) * CH := by have := CH_nonneg; positivity
  have hC₃ : (0 : ℝ) ≤ 16 * (187 / 8) * CH ^ 2 := by positivity
  have hM : ∀ᶠ N : ℕ in atTop, (Mx N : ℝ) ≤ (16 * (187 / 8) * CH) * PP c N ^ 10 * (((C N 3 : ℕ) : ℝ) + 8) ^ ((29 : ℝ) / 10) := by
    filter_upwards [eventually_ge_atTop 16] with N hN
    have h := (hb N hN).1
    have h5p : PP c N ^ 5 ≤ PP c N ^ 10 := pow_le_pow_right₀ (PP_ge_one c N) (by norm_num)
    have hu : (0 : ℝ) ≤ (((C N 3 : ℕ) : ℝ) + 8) ^ ((29 : ℝ) / 10) := by positivity
    calc (Mx N : ℝ) ≤ (16 * (187 / 8) * CH) * PP c N ^ 5 * (((C N 3 : ℕ) : ℝ) + 8) ^ ((29 : ℝ) / 10) := h
      _ ≤ (16 * (187 / 8) * CH) * PP c N ^ 10 * (((C N 3 : ℕ) : ℝ) + 8) ^ ((29 : ℝ) / 10) := by
          apply mul_le_mul_of_nonneg_right _ hu
          exact mul_le_mul_of_nonneg_left h5p hC₂
  have hboot : ∀ᶠ N : ℕ in atTop, (N : ℝ) + 1 ≤ (16 * (187 / 8) * CH ^ 2) * PP c N ^ 10 * (((C N 3 : ℕ) : ℝ) + 8) ^ ((48 : ℝ) / 10) := by
    filter_upwards [eventually_ge_atTop 16] with N hN
    exact (boot N).trans (hb N hN).2
  have hend := abstract_end (fun N => C N 3) C3_tendsto (fun N => (Mx N : ℝ)) Hr (fun N => PP c N ^ 10)
    (16 * (187 / 8) * CH) (16 * (187 / 8) * CH ^ 2) hE hE1 hC₂ hC₃ hM hboot
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hend
  refine ⟨N₀, fun N hN j hj => ?_⟩
  have h : 64 * (Mx N : ℝ) ≤ ((C N 3 : ℕ) : ℝ) ^ 3 := hN₀ N hN
  have hA : (A j : ℝ) ≤ Mx N := by exact_mod_cast A_le_Mx hj
  have : (64 * A j : ℝ) ≤ ((C N 3 : ℕ) : ℝ) ^ 3 := by linarith
  exact_mod_cast this

end FactorCounting.Final

namespace FactorCounting

local notation3 "A" => OMA.S_oeis_a384336.a

/-- **5 occurs infinitely often in A384336** (OEIS A384336, the official sequence `OMA.S_oeis_a384336.a`,
0-based). -/
theorem five_infinite : {i : ℕ | A i = 5}.Infinite := by
  by_contra h5
  exact FactorCounting.Adjoin.five_of_max_bound h5 (FactorCounting.Final.hM_of_h5 h5)

end FactorCounting

