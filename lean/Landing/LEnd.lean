import Mathlib

/-!
# Abstract ending

`Small f` means `f N ≤ N^δ` eventually for every `δ > 0` (i.e. `f = N^{o(1)}`), with
closure lemmas, and `abstract_end`, the purely analytic final step:
from `Mx ≤ C₂ E u^{2.9}` and `N + 1 ≤ C₃ E u^{4.8}` (`u = U + 8`, `E = N^{o(1)}`, `U → ∞`)
we get `64 Mx ≤ U^3` eventually.
-/

namespace FactorCounting.Final

open Filter

/-- `f` is `N^{o(1)}`. -/
def Small (f : ℕ → ℝ) : Prop := ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, f N ≤ (N : ℝ) ^ δ

theorem Small.mono {f g : ℕ → ℝ} (hg : Small g) (h : ∀ᶠ N : ℕ in atTop, f N ≤ g N) : Small f := by
  intro δ hδ
  filter_upwards [hg δ hδ, h] with N h1 h2 using h2.trans h1

lemma rpow_half_mul_half (N : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (δ / 2) = (N : ℝ) ^ δ := by
  rw [← Real.rpow_add' (Nat.cast_nonneg N) (by linarith)]
  congr 1; ring

theorem Small.mul {f g : ℕ → ℝ} (hf : Small f) (hg : Small g) (hf0 : ∀ N, 0 ≤ f N)
    (hg0 : ∀ N, 0 ≤ g N) : Small (fun N => f N * g N) := by
  intro δ hδ
  filter_upwards [hf (δ / 2) (by linarith), hg (δ / 2) (by linarith)] with N h1 h2
  rw [← rpow_half_mul_half N δ hδ]
  exact mul_le_mul h1 h2 (hg0 N) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

theorem Small.const_mul {f : ℕ → ℝ} (c : ℝ) (hc : 0 ≤ c) (hf : Small f) (hf0 : ∀ N, 0 ≤ f N) :
    Small (fun N => c * f N) := by
  intro δ hδ
  have ht : Tendsto (fun N : ℕ => (N : ℝ) ^ (δ / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hf (δ / 2) (by linarith), ht.eventually_ge_atTop c] with N h1 h2
  rw [← rpow_half_mul_half N δ hδ]
  exact mul_le_mul h2 h1 (hf0 N) (Real.rpow_nonneg (Nat.cast_nonneg N) _)

theorem Small.pow {f : ℕ → ℝ} (hf : Small f) (hf0 : ∀ N, 0 ≤ f N) (k : ℕ) :
    Small (fun N => f N ^ k) := by
  induction k with
  | zero =>
    intro δ hδ
    filter_upwards [eventually_ge_atTop 1] with N hN
    simp only [pow_zero]
    exact Real.one_le_rpow (by exact_mod_cast hN) hδ.le
  | succ k ih =>
    have := ih.mul hf (fun N => pow_nonneg (hf0 N) k) hf0
    simpa [pow_succ] using this

/-- The real-variable core of `abstract_end`. -/
lemma end_real {n x Mx E C₂ K : ℝ} (hn : 1 ≤ n) (hx : 8 ≤ x) (hK : 1 ≤ K) (hC₂ : 0 ≤ C₂)
    (hEa : E ≤ n ^ ((1 : ℝ) / 2)) (hEb : E ≤ n ^ ((1 : ℝ) / 1000))
    (hM : Mx ≤ C₂ * E * (x + 8) ^ ((29 : ℝ) / 10))
    (hb : n + 1 ≤ K * E * (x + 8) ^ ((48 : ℝ) / 10))
    (hbig : 512 * C₂ * K ^ ((1 : ℝ) / 500) ≤ x ^ ((904 : ℝ) / 10000)) :
    64 * Mx ≤ x ^ 3 := by
  obtain ⟨u, hu⟩ : ∃ u, u = x + 8 := ⟨_, rfl⟩
  rw [← hu] at hM hb
  have hu0 : 0 < u := by linarith
  have hx0 : 0 < x := by linarith
  obtain ⟨s, hs⟩ : ∃ s, s = n ^ ((1 : ℝ) / 2) := ⟨_, rfl⟩
  rw [← hs] at hEa
  have hs0 : 0 < s := by rw [hs]; exact Real.rpow_pos_of_pos (by linarith) _
  have hss : s * s = n := by
    rw [hs, ← Real.rpow_add (by linarith)]; norm_num
  obtain ⟨w, hw⟩ : ∃ w, w = u ^ ((48 : ℝ) / 10) := ⟨_, rfl⟩
  rw [← hw] at hb
  have hw0 : 0 ≤ w := by rw [hw]; exact Real.rpow_nonneg hu0.le _
  have h1 : s * s ≤ s * (K * w) := by
    have : K * E * w ≤ K * s * w :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEa (by linarith)) hw0
    nlinarith
  have h2 : s ≤ K * w := le_of_mul_le_mul_left h1 hs0
  have h3 : n ^ ((1 : ℝ) / 1000) = s ^ ((1 : ℝ) / 500) := by
    rw [hs, ← Real.rpow_mul (by linarith)]; norm_num
  have h4 : E ≤ K ^ ((1 : ℝ) / 500) * u ^ ((48 : ℝ) / 10 * (1 / 500)) := by
    calc E ≤ s ^ ((1 : ℝ) / 500) := h3 ▸ hEb
      _ ≤ (K * w) ^ ((1 : ℝ) / 500) := Real.rpow_le_rpow hs0.le h2 (by norm_num)
      _ = _ := by
        rw [Real.mul_rpow (by linarith) hw0, hw, ← Real.rpow_mul hu0.le]
  obtain ⟨A, hA⟩ : ∃ A, A = K ^ ((1 : ℝ) / 500) := ⟨_, rfl⟩
  rw [← hA] at h4 hbig
  have hA0 : 0 ≤ A := by rw [hA]; exact Real.rpow_nonneg (by linarith) _
  have h5 : Mx ≤ C₂ * A * u ^ ((29096 : ℝ) / 10000) := by
    have e : u ^ ((29096 : ℝ) / 10000) = u ^ ((48 : ℝ) / 10 * (1 / 500)) * u ^ ((29 : ℝ) / 10) := by
      rw [← Real.rpow_add hu0]; norm_num
    rw [e]
    calc Mx ≤ C₂ * E * u ^ ((29 : ℝ) / 10) := hM
      _ ≤ C₂ * (A * u ^ ((48 : ℝ) / 10 * (1 / 500))) * u ^ ((29 : ℝ) / 10) := by
        gcongr
      _ = _ := by ring
  have h6 : u ^ ((29096 : ℝ) / 10000) ≤ 8 * x ^ ((29096 : ℝ) / 10000) := by
    calc u ^ ((29096 : ℝ) / 10000) ≤ (2 * x) ^ ((29096 : ℝ) / 10000) :=
          Real.rpow_le_rpow hu0.le (by linarith) (by norm_num)
      _ = 2 ^ ((29096 : ℝ) / 10000) * x ^ ((29096 : ℝ) / 10000) :=
          Real.mul_rpow (by norm_num) hx0.le
      _ ≤ 2 ^ (3 : ℝ) * x ^ ((29096 : ℝ) / 10000) := by
          gcongr
          · norm_num
          · norm_num
      _ = 8 * x ^ ((29096 : ℝ) / 10000) := by norm_num
  have h7 : x ^ 3 = x ^ ((904 : ℝ) / 10000) * x ^ ((29096 : ℝ) / 10000) := by
    rw [← Real.rpow_add hx0, ← Real.rpow_natCast]; norm_num
  have hp : 0 ≤ x ^ ((29096 : ℝ) / 10000) := Real.rpow_nonneg hx0.le _
  have hq : 0 ≤ u ^ ((29096 : ℝ) / 10000) := Real.rpow_nonneg hu0.le _
  rw [h7]
  calc 64 * Mx ≤ 64 * (C₂ * A * u ^ ((29096 : ℝ) / 10000)) := by linarith
    _ ≤ 64 * (C₂ * A * (8 * x ^ ((29096 : ℝ) / 10000))) := by
        gcongr
    _ = 512 * C₂ * A * x ^ ((29096 : ℝ) / 10000) := by ring
    _ ≤ _ := by gcongr

theorem abstract_end (U : ℕ → ℕ) (hU : Tendsto U atTop atTop) (Mx Hh E : ℕ → ℝ) (C₂ C₃ : ℝ)
    (hE : Small E) (hE1 : ∀ N, 1 ≤ E N) (hC₂ : 0 ≤ C₂) (hC₃ : 0 ≤ C₃)
    (hM : ∀ᶠ N : ℕ in atTop, Mx N ≤ C₂ * E N * ((U N : ℝ) + 8) ^ ((29 : ℝ) / 10))
    (hboot : ∀ᶠ N : ℕ in atTop, (N : ℝ) + 1 ≤ C₃ * E N * ((U N : ℝ) + 8) ^ ((48 : ℝ) / 10)) :
    ∀ᶠ N : ℕ in atTop, 64 * Mx N ≤ ((U N : ℝ)) ^ 3 := by
  have hUr : Tendsto (fun N => (U N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hU
  have hUp : Tendsto (fun N => (U N : ℝ) ^ ((904 : ℝ) / 10000)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp hUr
  filter_upwards [eventually_ge_atTop 1, hE (1 / 2) (by norm_num), hE (1 / 1000) (by norm_num),
    hM, hboot, hUr.eventually_ge_atTop 8,
    hUp.eventually_ge_atTop (512 * C₂ * (max C₃ 1) ^ ((1 : ℝ) / 500))] with N hN ha hb hm hbt hx hbig
  refine end_real (n := (N : ℝ)) (E := E N) (K := max C₃ 1) (by exact_mod_cast hN) hx
    (le_max_right _ _) hC₂ ha hb hm ?_ hbig
  refine hbt.trans ?_
  have := hE1 N
  gcongr
  exact le_max_left _ _

end FactorCounting.Final
