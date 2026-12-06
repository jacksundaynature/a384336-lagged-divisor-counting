import Landing.LParams

/-!
# Explicit asymptotics of the final parameters

Each quantity below is `N^{o(1)}`: for every `δ > 0` it is eventually `≤ N^δ`.
Everything is reduced to natural-number bounds in `ℓ = ⌊log₂ N⌋`, `s = ⌊√ℓ⌋`,
`j = ⌊log₂ (s + 2)⌋`, via `le_rpow_of_two_pow` (if `f N ≤ 2^(g N)` and `M·g N ≤ ℓ` eventually
for every `M`, then `f N ≤ N^δ` eventually).  Also `Lam_le`: `Lam c k ≤ 2^(D (k+1)²)`.
-/

namespace FactorCounting.Final

open Filter

/-! ### Elementary natural-number facts -/

theorem two_pow_ge (n : ℕ) : n + 1 ≤ 2 ^ n := Nat.lt_two_pow_self

theorem log2_le_of_lt {y t : ℕ} (h : y < 2 ^ (t + 1)) : Nat.log 2 y ≤ t := by
  rcases Nat.eq_zero_or_pos y with rfl | hy
  · simp
  · exact Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (by omega) h)

theorem aux_lin (A L : ℕ) (hL : 4 * A ≤ L) : A * (L + 1) ≤ 2 ^ L := by
  obtain ⟨a, rfl⟩ : ∃ a, L = a + 2 * A := ⟨L - 2 * A, by omega⟩
  have h1 := two_pow_ge a
  have h2 := two_pow_ge (2 * A)
  have : (a + 1) * (2 * A + 1) ≤ 2 ^ (a + 2 * A) := by
    rw [pow_add]; exact Nat.mul_le_mul h1 h2
  have hA : 2 * A ≤ a := by omega
  have : A * (a + 2 * A + 1) ≤ (a + 1) * (2 * A + 1) := by nlinarith
  omega

theorem aux_sq (A L : ℕ) (hL : 32 * A ≤ L) : A * (L + 1) ^ 2 ≤ 2 ^ L := by
  obtain ⟨m, hm⟩ : ∃ m, m = L / 2 := ⟨_, rfl⟩
  have h1 : L + 1 ≤ 2 * (m + 1) := by omega
  have h2 := aux_lin (4 * A) m (by omega)
  have h3 := two_pow_ge m
  have h4 : 2 ^ m * 2 ^ m ≤ 2 ^ L := by
    rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc A * (L + 1) ^ 2 ≤ A * (2 * (m + 1)) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (4 * A * (m + 1)) * (m + 1) := by ring
    _ ≤ 2 ^ m * 2 ^ m := Nat.mul_le_mul h2 h3
    _ ≤ 2 ^ L := h4

/-- `A (log₂ x + 1)² ≤ x` eventually. -/
theorem fund (A : ℕ) : ∀ᶠ x : ℕ in atTop, A * (Nat.log 2 x + 1) ^ 2 ≤ x := by
  filter_upwards [eventually_ge_atTop (2 ^ (32 * A))] with x hx
  have hx0 : x ≠ 0 := by have := Nat.one_le_two_pow (n := 32 * A); omega
  have hL : 32 * A ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) hx
  exact (aux_sq A _ hL).trans (Nat.pow_log_le_self 2 hx0)

/-! ### The basic sizes -/

/-- `s N = ⌊√ℓ⌋`. -/
def sN (N : ℕ) : ℕ := Nat.sqrt (ell N)
/-- `j N = ⌊log₂ (yN N + 1)⌋ = ⌊log₂ (s + 2)⌋`. -/
def jN (N : ℕ) : ℕ := Nat.log 2 (yN N + 1)

theorem yN_eq (N : ℕ) : yN N = sN N + 1 := rfl

theorem sN_sq (N : ℕ) : sN N * sN N ≤ ell N := Nat.sqrt_le (ell N)

theorem sN_le (N : ℕ) : sN N ≤ ell N := by
  have := sN_sq N
  rcases Nat.eq_zero_or_pos (sN N) with h | h
  · omega
  · nlinarith

theorem jN_Ly (N : ℕ) (hN : N ≠ 0) : jN N * Ly N ≤ ell N := by
  have h1 : 2 ^ jN N ≤ yN N + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : (yN N + 1) ^ Ly N ≤ N := Nat.pow_log_le_self _ hN
  have h3 : 2 ^ (jN N * Ly N) ≤ N := by
    rw [pow_mul]; exact (Nat.pow_le_pow_left h1 _).trans h2
  exact Nat.le_log_of_pow_le (by norm_num) h3

theorem ell2_le (N : ℕ) : ell2 N ≤ 2 * jN N + 1 := by
  unfold ell2
  apply log2_le_of_lt
  have h1 : yN N + 1 < 2 ^ (jN N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : ell N < (sN N + 1) * (sN N + 1) := Nat.lt_succ_sqrt (ell N)
  rw [yN_eq] at h1
  have h3 : (sN N + 2) * (sN N + 2) ≤ 2 ^ (jN N + 1) * 2 ^ (jN N + 1) := Nat.mul_le_mul h1.le h1.le
  rw [← pow_add] at h3
  have : jN N + 1 + (jN N + 1) = 2 * jN N + 1 + 1 := by ring
  rw [this] at h3
  nlinarith

theorem ell_lt (N : ℕ) : N < 2 ^ (ell N + 1) := Nat.lt_pow_succ_log_self (by norm_num) N

theorem ell_lt2 (N : ℕ) : ell N + 1 < 2 ^ (ell2 N + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

theorem tendsto_sN : Tendsto sN atTop atTop := by
  rw [tendsto_atTop_atTop]
  refine fun b => ⟨2 ^ (b * b), fun N hN => ?_⟩
  exact Nat.le_sqrt.mpr (Nat.le_log_of_pow_le (by norm_num) hN)

theorem tendsto_jN : Tendsto jN atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  obtain ⟨N0, hN0⟩ := (tendsto_atTop_atTop.mp tendsto_sN) (2 ^ b)
  refine ⟨N0, fun N hN => ?_⟩
  have := hN0 N hN
  exact Nat.le_log_of_pow_le (by norm_num) (by rw [yN_eq]; omega)

/-- `B (j+1)² ≤ s` eventually. -/
theorem ev_js (B : ℕ) : ∀ᶠ N : ℕ in atTop, B * (jN N + 1) ^ 2 ≤ sN N := by
  have ht : Tendsto (fun N => sN N + 2) atTop atTop := (tendsto_add_atTop_nat 2).comp tendsto_sN
  filter_upwards [ht.eventually (fund (2 * B)), tendsto_sN.eventually (eventually_ge_atTop 2)]
    with N h1 h2
  have : jN N = Nat.log 2 (sN N + 2) := rfl
  rw [← this] at h1
  have e : 2 * B * (jN N + 1) ^ 2 = 2 * (B * (jN N + 1) ^ 2) := by ring
  rw [e] at h1
  generalize B * (jN N + 1) ^ 2 = X at h1 ⊢
  omega

/-- `B (log₂(j+1) + 1) ≤ j` eventually. -/
theorem ev_jj (B : ℕ) : ∀ᶠ N : ℕ in atTop, B * (Nat.log 2 (jN N + 1) + 1) ≤ jN N := by
  have ht : Tendsto (fun N => jN N + 1) atTop atTop := (tendsto_add_atTop_nat 1).comp tendsto_jN
  filter_upwards [ht.eventually (fund (2 * B)), tendsto_jN.eventually (eventually_ge_atTop 1)]
    with N h1 h2
  have h3 : Nat.log 2 (jN N + 1) + 1 ≤ (Nat.log 2 (jN N + 1) + 1) ^ 2 := by nlinarith
  have h4 := Nat.mul_le_mul_left (2 * B) h3
  generalize Nat.log 2 (jN N + 1) + 1 = Y at h1 h4 ⊢
  generalize Y ^ 2 = Z at h1 h4
  have e1 : 2 * B * Y = 2 * (B * Y) := by ring
  have e2 : 2 * B * Z = 2 * (B * Z) := by ring
  rw [e1] at h4; rw [e2] at h1 h4
  generalize B * Y = U at h4 ⊢
  generalize B * Z = V at h1 h4
  omega

/-! ### The reduction to `2^g` -/

theorem le_rpow_of_two_pow (δ : ℝ) (hδ : 0 < δ) (f : ℕ → ℝ) (g : ℕ → ℕ)
    (hf : ∀ᶠ N : ℕ in atTop, f N ≤ (2 : ℝ) ^ (g N))
    (hg : ∀ M : ℕ, ∀ᶠ N : ℕ in atTop, M * g N ≤ ell N) :
    ∀ᶠ N : ℕ in atTop, f N ≤ (N : ℝ) ^ δ := by
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / δ)
  filter_upwards [hf, hg M, eventually_ge_atTop 1] with N h1 h2 h3
  refine h1.trans ?_
  have hN : (2 : ℝ) ^ (ell N) ≤ N := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2' : (M : ℝ) * g N ≤ ell N := by exact_mod_cast h2
  have hMd : 1 ≤ (M : ℝ) * δ := by rw [div_le_iff₀ hδ] at hM; linarith
  have hg0 : (0 : ℝ) ≤ g N := by positivity
  have : (g N : ℝ) ≤ δ * ell N := by nlinarith
  calc (2 : ℝ) ^ (g N) = (2 : ℝ) ^ ((g N : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
    _ ≤ (2 : ℝ) ^ (δ * ell N) := Real.rpow_le_rpow_of_exponent_le (by norm_num) this
    _ = ((2 : ℝ) ^ (ell N)) ^ δ := by
      rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hN hδ.le

/-! ### Growth of `Lam` -/

/-- Growth of `Lam`: `log₂ Lam = O(k²)`. -/
theorem Lam_le (c : ℕ) : ∃ D : ℕ, ∀ k, FactorCounting.Cross.Lam c k ≤ 2 ^ (D * (k + 1) ^ 2) := by
  refine ⟨2 * c + 12, fun k => ?_⟩
  induction k with
  | zero =>
    show 3 ≤ 2 ^ ((2 * c + 12) * (0 + 1) ^ 2)
    have : 2 ^ 2 ≤ 2 ^ ((2 * c + 12) * (0 + 1) ^ 2) := Nat.pow_le_pow_right (by norm_num) (by nlinarith)
    norm_num at this ⊢; omega
  | succ k ih =>
    rw [FactorCounting.Cross.Lam_succ]
    obtain ⟨D, hD⟩ : ∃ D, D = 2 * c + 12 := ⟨_, rfl⟩
    rw [← hD] at ih ⊢
    obtain ⟨L, hL⟩ : ∃ L, L = FactorCounting.Cross.Lam c k := ⟨_, rfl⟩
    rw [← hL] at ih ⊢
    obtain ⟨E, hE⟩ : ∃ E, E = D * (k + 1) ^ 2 := ⟨_, rfl⟩
    rw [← hE] at ih
    obtain ⟨m, hm⟩ : ∃ m, m = c + 1 + 2 ^ (k + 1) * L := ⟨_, rfl⟩
    rw [← hm]
    have hm1 : m ≤ 2 ^ (E + k + c + 2) := by
      have a1 : c + 1 ≤ 2 ^ (E + k + c + 1) :=
        (two_pow_ge c).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      have a2 : 2 ^ (k + 1) * L ≤ 2 ^ (E + k + c + 1) := by
        calc 2 ^ (k + 1) * L ≤ 2 ^ (k + 1) * 2 ^ E := Nat.mul_le_mul_left _ ih
          _ = 2 ^ (k + 1 + E) := (pow_add 2 (k + 1) E).symm
          _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ]; omega
    have hlog : Nat.log 2 m ≤ E + k + c + 2 := by
      have := Nat.log_mono_right (b := 2) hm1
      rwa [Nat.log_pow (by norm_num)] at this
    have hP : E + k + c + 2 + 4 ≤ 2 ^ (D + 2 * k + c + 7) := by
      have b1 : D ≤ 2 ^ D := (two_pow_ge D).trans' (by omega)
      have b2 : (k + 1) ^ 2 ≤ 2 ^ (k * 2) := by
        rw [pow_mul]; exact Nat.pow_le_pow_left (two_pow_ge k) 2
      have b3 : E ≤ 2 ^ (D + k * 2) := by rw [hE, pow_add]; exact Nat.mul_le_mul b1 b2
      have b4 : k + c + 6 ≤ 2 ^ (k + c + 6) := (two_pow_ge _).trans' (by omega)
      have b5 : 2 ^ (D + k * 2) ≤ 2 ^ (D + 2 * k + c + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have b6 : 2 ^ (k + c + 6) ≤ 2 ^ (D + 2 * k + c + 6) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (D + 2 * k + c + 7) = 2 * 2 ^ (D + 2 * k + c + 6) := by rw [pow_succ]; ring
      omega
    have hfin : 1 + 4 * m * (Nat.log 2 m + 4) ≤ 2 ^ (E + k + c + 2 + (D + 2 * k + c + 7) + 3) := by
      have h1 := Nat.mul_le_mul hm1 (show Nat.log 2 m + 4 ≤ 2 ^ (D + 2 * k + c + 7) by omega)
      rw [← pow_add] at h1
      have e : 2 ^ (E + k + c + 2 + (D + 2 * k + c + 7) + 3) =
          8 * 2 ^ (E + k + c + 2 + (D + 2 * k + c + 7)) := by rw [pow_add]; ring
      have h2 : 1 ≤ 2 ^ (E + k + c + 2 + (D + 2 * k + c + 7)) := Nat.one_le_two_pow
      have e2 : 4 * m * (Nat.log 2 m + 4) = 4 * (m * (Nat.log 2 m + 4)) := by ring
      rw [e, e2]
      generalize m * (Nat.log 2 m + 4) = W at h1 ⊢
      generalize 2 ^ (E + k + c + 2 + (D + 2 * k + c + 7)) = V at h1 h2 ⊢
      omega
    refine hfin.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    rw [hE]; subst hD; nlinarith

/-! ### Shifts `N ↦ N + k` -/

theorem ell_shift {N k : ℕ} (hk : k ≤ N) : ell (N + k) ≤ ell N + 1 := by
  unfold ell; apply log2_le_of_lt
  have := ell_lt N
  rw [pow_succ]; unfold ell at this; omega

theorem ell2_shift {N k : ℕ} (hk : k ≤ N) : ell2 (N + k) ≤ ell2 N + 1 := by
  unfold ell2; apply log2_le_of_lt
  have h1 := ell_shift hk
  have h2 := ell_lt2 N
  unfold ell2 at h2
  rw [pow_succ]; omega

theorem RN_lt {N k : ℕ} (hk : 3 * k + 10 ≤ N) :
    FactorCounting.Cross.RN (N + k) < 2 ^ (ell2 N + 6) := by
  unfold FactorCounting.Cross.RN
  have h1 : Nat.log 2 (3 * (N + k) + 10) ≤ ell N + 2 := by
    apply log2_le_of_lt
    have := ell_lt N
    have e : 2 ^ (ell N + 2 + 1) = 4 * 2 ^ (ell N + 1) := by rw [pow_succ, pow_succ]; ring
    omega
  have h2 := ell_lt2 N
  have e : 2 ^ (ell2 N + 6) = 32 * 2 ^ (ell2 N + 1) := by rw [show ell2 N + 6 = ell2 N + 1 + 5 by omega, pow_add]; ring
  omega

theorem zN_le {N k : ℕ} (hk : 3 * k + 10 ≤ N) : FactorCounting.Cross.zN (N + k) ≤ ell2 N + 8 := by
  unfold FactorCounting.Cross.zN
  have := log2_le_of_lt (show FactorCounting.Cross.RN (N + k) < 2 ^ (ell2 N + 5 + 1) from RN_lt hk)
  omega

/-! ### The statements -/

theorem Tb_le (N : ℕ) : Tb N ≤ 2 ^ ((ell2 N + 1) * yN N + Ly N) := by
  unfold Tb; rw [pow_add, pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (ell_lt2 N).le _) le_rfl

theorem Tb_small (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ N : ℕ in atTop, (Tb N : ℝ) ≤ (N : ℝ) ^ δ := by
  refine le_rpow_of_two_pow δ hδ (fun N => (Tb N : ℝ)) (fun N => (ell2 N + 1) * yN N + Ly N)
    (Eventually.of_forall fun N => by exact_mod_cast Tb_le N) ?_
  intro M
  filter_upwards [ev_js (8 * M), ev_jj (2 * M), eventually_ge_atTop 1,
    tendsto_sN.eventually (eventually_ge_atTop 1)] with N h1 h2 h3 h4
  have a1 := jN_Ly N (by omega)
  have a2 := ell2_le N
  have a3 := sN_sq N
  rw [yN_eq]
  have b1 : 2 * M ≤ jN N := (Nat.le_mul_of_pos_right _ (by omega)).trans h2
  have b2 : 8 * M * (jN N + 1) ≤ sN N := (Nat.mul_le_mul_left _ (by nlinarith)).trans h1
  have b3 : 2 * M * Ly N ≤ ell N := (Nat.mul_le_mul_right _ b1).trans a1
  have c1 : ell2 N + 1 ≤ 2 * (jN N + 1) := by omega
  have c2 : M * ((ell2 N + 1) * (sN N + 1)) ≤ M * (2 * (jN N + 1) * (sN N + 1)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ c1)
  have c3 : 8 * M * (jN N + 1) * (sN N + 1) ≤ sN N * (sN N + 1) := Nat.mul_le_mul_right _ b2
  have c4 : sN N * (sN N + 1) ≤ 2 * (sN N * sN N) := by nlinarith
  show M * ((ell2 N + 1) * (sN N + 1) + Ly N) ≤ ell N
  nlinarith

theorem Sb_le (N : ℕ) : Sb N ≤ 9 / 2 + 4 * ((ell2 N : ℝ) + 1) := by
  unfold Sb
  have h : ((ell N : ℝ) + 1) ≤ (2 : ℝ) ^ (ell2 N + 1) := by exact_mod_cast (ell_lt2 N).le
  have hl2 : Real.log 2 ≤ 1 := by have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
  have : Real.log ((ell N : ℝ) + 1) ≤ (ell2 N : ℝ) + 1 := by
    calc Real.log ((ell N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (ell2 N + 1)) := Real.log_le_log (by positivity) h
      _ = ((ell2 N : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
      _ ≤ ((ell2 N : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hl2 (by positivity)
      _ = _ := by ring
  linarith

theorem Sb_nonneg (N : ℕ) : 0 ≤ Sb N := by
  unfold Sb
  have h0 : (0 : ℝ) ≤ ell N := by positivity
  have : 0 ≤ Real.log ((ell N : ℝ) + 1) := Real.log_nonneg (by linarith)
  linarith

theorem qSb_le (q : ℝ) (hq : 0 < q) (N : ℕ) :
    q * Sb N + 1 ≤ (2 : ℝ) ^ (⌈9 * q + 1⌉₊ + Nat.log 2 (ell2 N + 1) + 1) := by
  have hQ : 9 * q + 1 ≤ (⌈9 * q + 1⌉₊ : ℝ) := Nat.le_ceil _
  have hQ2 : (⌈9 * q + 1⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈9 * q + 1⌉₊ := by
    exact_mod_cast (two_pow_ge _).trans' (Nat.le_succ _)
  have he : ((ell2 N : ℝ) + 1) ≤ (2 : ℝ) ^ (Nat.log 2 (ell2 N + 1) + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by norm_num) (ell2 N + 1)).le
  have hS := Sb_le N
  have he0 : (0 : ℝ) ≤ ell2 N := by positivity
  calc q * Sb N + 1 ≤ q * (9 / 2 + 4 * ((ell2 N : ℝ) + 1)) + 1 := by nlinarith
    _ ≤ (9 * q + 1) * ((ell2 N : ℝ) + 1) := by nlinarith
    _ ≤ (2 : ℝ) ^ ⌈9 * q + 1⌉₊ * (2 : ℝ) ^ (Nat.log 2 (ell2 N + 1) + 1) :=
        mul_le_mul (hQ.trans hQ2) he (by positivity) (by positivity)
    _ = _ := by rw [← pow_add, add_assoc]

theorem lowrank_le (q : ℝ) (hq : 0 < q) (N : ℕ) :
    ((K5 N : ℝ) + 1) * (q * Sb N + 1) ^ (K5 N) ≤
      (2 : ℝ) ^ ((K5 N + 1) * (⌈9 * q + 1⌉₊ + Nat.log 2 (ell2 N + 1) + 2)) := by
  have a : (K5 N : ℝ) + 1 ≤ (2 : ℝ) ^ (K5 N) := by exact_mod_cast two_pow_ge (K5 N)
  have h0 : 0 ≤ q * Sb N + 1 := by have := Sb_nonneg N; positivity
  have b := pow_le_pow_left₀ h0 (qSb_le q hq N) (K5 N)
  calc ((K5 N : ℝ) + 1) * (q * Sb N + 1) ^ (K5 N)
      ≤ (2 : ℝ) ^ (K5 N) * ((2 : ℝ) ^ (⌈9 * q + 1⌉₊ + Nat.log 2 (ell2 N + 1) + 1)) ^ (K5 N) :=
        mul_le_mul a b (pow_nonneg h0 _) (pow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (K5 N + (⌈9 * q + 1⌉₊ + Nat.log 2 (ell2 N + 1) + 1) * K5 N) := by
        rw [← pow_mul, ← pow_add]
    _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by nlinarith)

theorem lowrank_small (δ : ℝ) (hδ : 0 < δ) (q : ℝ) (hq : 0 < q) :
    ∀ᶠ N : ℕ in atTop, ((K5 N : ℝ) + 1) * (q * Sb N + 1) ^ (K5 N) ≤ (N : ℝ) ^ δ := by
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = ⌈9 * q + 1⌉₊ := ⟨_, rfl⟩
  refine le_rpow_of_two_pow δ hδ (fun N => ((K5 N : ℝ) + 1) * (q * Sb N + 1) ^ (K5 N))
    (fun N => (K5 N + 1) * (Q + Nat.log 2 (ell2 N + 1) + 2))
    (Eventually.of_forall fun N => by rw [hQ]; exact lowrank_le q hq N) ?_
  intro M
  filter_upwards [ev_js (270 * M * (Q + 3)), ev_jj (4 * M * (Q + 3)), ev_jj 1, eventually_ge_atTop 1,
    tendsto_sN.eventually (eventually_ge_atTop 1)] with N h1 h2 h2' h3 h4
  show M * ((K5 N + 1) * (Q + Nat.log 2 (ell2 N + 1) + 2)) ≤ ell N
  have a1 := jN_Ly N (by omega)
  have a2 := ell2_le N
  have a3 := sN_sq N
  obtain ⟨u, hu⟩ : ∃ u, u = jN N + 1 := ⟨_, rfl⟩
  obtain ⟨lam, hlam⟩ : ∃ l, l = Nat.log 2 (jN N + 1) := ⟨_, rfl⟩
  rw [← hlam] at h2 h2'
  have hl3 : Nat.log 2 (ell2 N + 1) ≤ lam + 1 := by
    apply log2_le_of_lt
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) (jN N + 1)
    rw [← hlam] at this
    rw [pow_succ]; omega
  obtain ⟨T, hT⟩ : ∃ T, T = Q + Nat.log 2 (ell2 N + 1) + 2 := ⟨_, rfl⟩
  rw [← hT]
  have hT1 : T ≤ (Q + 3) * (lam + 1) := by rw [hT]; nlinarith
  have hT2 : T ≤ (Q + 3) * u := by rw [hT, hu]; nlinarith
  -- part A
  have pA0 : 4 * M * T ≤ jN N := by
    calc 4 * M * T ≤ 4 * M * ((Q + 3) * (lam + 1)) := Nat.mul_le_mul_left _ hT1
      _ = 4 * M * (Q + 3) * (lam + 1) := by ring
      _ ≤ jN N := h2
  have pA : 4 * M * T * Ly N ≤ ell N := (Nat.mul_le_mul_right _ pA0).trans a1
  -- part B
  obtain ⟨R, hR⟩ : ∃ R, R = 3 * yN N * (ell2 N + 1) + 36 * (ell2 N + 1) + 51 := ⟨_, rfl⟩
  have hK : K5 N + 1 = 2 * Ly N + R := by rw [hR]; unfold K5; ring
  have hR1 : R ≤ 135 * sN N * u := by
    rw [hR, yN_eq]
    have : ell2 N + 1 ≤ 2 * u := by omega
    have hu1 : 1 ≤ u := by omega
    nlinarith
  have pB0 : R * T ≤ 135 * (Q + 3) * (sN N * u * u) := by
    calc R * T ≤ (135 * sN N * u) * ((Q + 3) * u) := Nat.mul_le_mul hR1 hT2
      _ = _ := by ring
  have pB1 : 270 * M * (Q + 3) * u ^ 2 ≤ sN N := by rw [hu]; exact h1
  have pB2 : 270 * M * (Q + 3) * u ^ 2 * sN N ≤ sN N * sN N := Nat.mul_le_mul_right _ pB1
  have pB : 2 * (M * (R * T)) ≤ ell N := by
    calc 2 * (M * (R * T)) ≤ 2 * (M * (135 * (Q + 3) * (sN N * u * u))) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ pB0)
      _ = 270 * M * (Q + 3) * u ^ 2 * sN N := by ring
      _ ≤ ell N := pB2.trans a3
  rw [hK]
  nlinarith

theorem lam_arith {M D B u s l K z : ℕ} (hB : B = 269361 * M * D + 1) (h1 : B * u ^ 2 ≤ s)
    (hs : s * s ≤ l) (k1 : K + 1 ≤ 173 * u) (k2 : z ≤ 9 * u) : M * (D * (K + 1) ^ 2 * z) ≤ l := by
  have k3 : (K + 1) ^ 2 ≤ (173 * u) ^ 2 := Nat.pow_le_pow_left k1 2
  have k4 : M * (D * (K + 1) ^ 2 * z) ≤ M * (D * (173 * u) ^ 2 * (9 * u)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.mul_le_mul_left _ k3) k2)
  have k5 : u ≤ s := by
    have e1 : u ≤ u ^ 2 := by nlinarith
    have e2 : u ^ 2 ≤ B * u ^ 2 := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have k6 : B * u ^ 2 * u ≤ s * s := Nat.mul_le_mul h1 k5
  have k7 : M * (D * (173 * u) ^ 2 * (9 * u)) ≤ B * u ^ 2 * u := by
    have e1 : M * (D * (173 * u) ^ 2 * (9 * u)) = 269361 * M * D * u ^ 2 * u := by ring
    rw [e1]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
  omega

theorem Lam_small (δ : ℝ) (hδ : 0 < δ) (c k : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      (FactorCounting.Cross.Lam c (Kc (N + k)) : ℝ) ^ ((FactorCounting.Cross.zN (N + k) : ℕ) : ℝ) ≤
        (N : ℝ) ^ δ := by
  obtain ⟨D, hD⟩ := Lam_le c
  refine le_rpow_of_two_pow δ hδ
    (fun N => (FactorCounting.Cross.Lam c (Kc (N + k)) : ℝ) ^ ((FactorCounting.Cross.zN (N + k) : ℕ) : ℝ))
    (fun N => D * (Kc (N + k) + 1) ^ 2 * FactorCounting.Cross.zN (N + k))
    (Eventually.of_forall fun N => ?_) ?_
  · show (FactorCounting.Cross.Lam c (Kc (N + k)) : ℝ) ^ ((FactorCounting.Cross.zN (N + k) : ℕ) : ℝ) ≤
      (2 : ℝ) ^ (D * (Kc (N + k) + 1) ^ 2 * FactorCounting.Cross.zN (N + k))
    rw [Real.rpow_natCast, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hD _) _
  intro M
  obtain ⟨B, hB⟩ : ∃ B, B = 269361 * M * D + 1 := ⟨_, rfl⟩
  filter_upwards [ev_js B, eventually_ge_atTop (3 * k + 10)] with N h1 h3
  show M * (D * (Kc (N + k) + 1) ^ 2 * FactorCounting.Cross.zN (N + k)) ≤ ell N
  have a2 := ell2_le N
  have a3 := sN_sq N
  have a4 := ell2_shift (show k ≤ N by omega)
  have a5 := zN_le h3
  obtain ⟨u, hu⟩ : ∃ u, u = jN N + 1 := ⟨_, rfl⟩
  rw [← hu] at h1
  have k1 : Kc (N + k) + 1 ≤ 173 * u := by unfold Kc; omega
  have k2 : FactorCounting.Cross.zN (N + k) ≤ 9 * u := by omega
  exact lam_arith hB h1 a3 k1 k2

theorem Kx_small (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (17 / 2 : ℝ) ^ (Kx (N + k)) * ((Kx (N + k)).factorial : ℝ) ≤ (N : ℝ) ^ δ := by
  refine le_rpow_of_two_pow δ hδ
    (fun N => (17 / 2 : ℝ) ^ (Kx (N + k)) * ((Kx (N + k)).factorial : ℝ))
    (fun N => Kx (N + k) * (Kx (N + k) + 4))
    (Eventually.of_forall fun N => ?_) ?_
  · show (17 / 2 : ℝ) ^ (Kx (N + k)) * ((Kx (N + k)).factorial : ℝ) ≤ (2 : ℝ) ^ (Kx (N + k) * (Kx (N + k) + 4))
    obtain ⟨n, hn⟩ : ∃ n, n = Kx (N + k) := ⟨_, rfl⟩
    rw [← hn]
    have h1 : (17 / 2 : ℝ) ^ n ≤ (2 : ℝ) ^ (4 * n) := by
      rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h2 : n.factorial ≤ 2 ^ (n * n) := by
      rw [pow_mul]
      exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (two_pow_ge n |>.trans' (Nat.le_succ n)) n)
    have h2' : (n.factorial : ℝ) ≤ (2 : ℝ) ^ (n * n) := by exact_mod_cast h2
    calc (17 / 2 : ℝ) ^ n * (n.factorial : ℝ) ≤ (2 : ℝ) ^ (4 * n) * (2 : ℝ) ^ (n * n) :=
          mul_le_mul h1 h2' (by positivity) (by positivity)
      _ = _ := by rw [← pow_add]; ring_nf
  intro M
  filter_upwards [ev_js (40800 * M), eventually_ge_atTop k] with N h1 h3
  show M * (Kx (N + k) * (Kx (N + k) + 4)) ≤ ell N
  have a2 := ell2_le N
  have a4 := ell2_shift h3
  have a6 := sN_le N
  obtain ⟨u, hu⟩ : ∃ u, u = jN N + 1 := ⟨_, rfl⟩
  rw [← hu] at h1
  have k1 : Kx (N + k) ≤ 200 * u := by unfold Kx; omega
  have k2 : Kx (N + k) + 4 ≤ 204 * u := by unfold Kx; omega
  have k3 : M * (Kx (N + k) * (Kx (N + k) + 4)) ≤ M * (200 * u * (204 * u)) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul k1 k2)
  have k4 : M * (200 * u * (204 * u)) = 40800 * M * u ^ 2 := by ring
  omega

theorem RN_small (δ : ℝ) (hδ : 0 < δ) (k : ℕ) :
    ∀ᶠ N : ℕ in atTop, (FactorCounting.Cross.RN (N + k) : ℝ) ≤ (N : ℝ) ^ δ := by
  refine le_rpow_of_two_pow δ hδ (fun N => (FactorCounting.Cross.RN (N + k) : ℝ))
    (fun N => ell2 N + 6) ?_ ?_
  · filter_upwards [eventually_ge_atTop (3 * k + 10)] with N hN
    exact_mod_cast (RN_lt hN).le
  intro M
  filter_upwards [ev_js (7 * M)] with N h1
  show M * (ell2 N + 6) ≤ ell N
  have a2 := ell2_le N
  have a6 := sN_le N
  obtain ⟨u, hu⟩ : ∃ u, u = jN N + 1 := ⟨_, rfl⟩
  rw [← hu] at h1
  have k1 : M * (ell2 N + 6) ≤ M * (7 * u) := Nat.mul_le_mul_left _ (by omega)
  have k2 : M * (7 * u) ≤ 7 * M * u ^ 2 := by
    have e1 : u ≤ u ^ 2 := by nlinarith
    have e2 := Nat.mul_le_mul_left (7 * M) e1
    have e3 : M * (7 * u) = 7 * M * u := by ring
    omega
  omega

theorem log_small (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, 1 + Real.log ((N : ℝ) + 1) ≤ (N : ℝ) ^ δ := by
  refine le_rpow_of_two_pow δ hδ (fun N => 1 + Real.log ((N : ℝ) + 1)) (fun N => ell2 N + 2)
    (Eventually.of_forall fun N => ?_) ?_
  · show 1 + Real.log ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (ell2 N + 2)
    have h : ((N : ℝ) + 1) ≤ (2 : ℝ) ^ (ell N + 1) := by exact_mod_cast (ell_lt N)
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have h1 : Real.log ((N : ℝ) + 1) ≤ (ell N : ℝ) + 1 := by
      calc Real.log ((N : ℝ) + 1) ≤ Real.log ((2 : ℝ) ^ (ell N + 1)) := Real.log_le_log (by positivity) h
        _ = ((ell N : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
        _ ≤ ((ell N : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hl2 (by positivity)
        _ = _ := by ring
    have h2 : ell N + 2 ≤ 2 ^ (ell2 N + 2) := by
      have := ell_lt2 N
      rw [pow_succ]; omega
    have h2' : (ell N : ℝ) + 2 ≤ (2 : ℝ) ^ (ell2 N + 2) := by exact_mod_cast h2
    linarith
  intro M
  filter_upwards [ev_js (3 * M)] with N h1
  show M * (ell2 N + 2) ≤ ell N
  have a2 := ell2_le N
  have a6 := sN_le N
  obtain ⟨u, hu⟩ : ∃ u, u = jN N + 1 := ⟨_, rfl⟩
  rw [← hu] at h1
  have k1 : M * (ell2 N + 2) ≤ M * (3 * u) := Nat.mul_le_mul_left _ (by omega)
  have k2 : M * (3 * u) ≤ 3 * M * u ^ 2 := by
    have e1 : u ≤ u ^ 2 := by nlinarith
    have e2 := Nat.mul_le_mul_left (3 * M) e1
    have e3 : M * (3 * u) = 3 * M * u := by ring
    omega
  omega

end FactorCounting.Final
