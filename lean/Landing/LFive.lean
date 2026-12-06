import Landing.LCubic
import Landing.LReturn

/-!
# The ending: a cubic-type bound for the maximum forces 5 to recur (note 13, §8)

0-based (`A i = a(i+1)`), `C N v = #{j ≤ N : A j = v}`, `U = C N 3`, `V = C N 4`.

**`five_of_max_bound`**: under `h5 : ¬ {i | A i = 5}.Infinite`, the single hypothesis
`hM : ∃ N₀, ∀ N ≥ N₀, ∀ j ≤ N, 64 · A j ≤ U_N³`
gives `False`. This isolates the whole analytic input (note 13 §§3–7: crossing estimate, transfer, return lemma,
which give `M_N ≤ U_N^{1+s+o(1)}` with `1 + s < 3`) in one explicit hypothesis.

Proof (note 13 §8): with `Y = ⌊U³/64⌋ ≥ A j` for `j ≤ N`,
* `cubic_bound_max`: `(U − E + 2)³ ≤ Y`, so `4(U − E + 2) ≤ U`, i.e. `4E ≥ 3U + 8`;
* `Ecount_bound_max`: `E ≤ π(U + V + 4) + K + C(sA ⌊√Y⌋ + 1, 4)`;
* `π(2 + n) ≤ n/2 + 2` (Mathlib `primeCounting_add_le` with modulus 2), `8(V + 4) ≤ U` (`lemma3`);
* the 4-count at `sA ⌊√Y⌋ + 1` is `< V₀` or satisfies `2⌊v/4⌋² ≤ ⌊√Y⌋ + 1` (`V_le_sqrt_U`), hence `≤ U/8 + 7`
  once `U ≥ 16384`;
so `4E ≤ 2.75 U + O(1)`, impossible for large `U` (and `U → ∞`, `C_three_sA`).
-/

namespace FactorCounting.Adjoin

open Finset

local notation3 "A" => OMA.S_oeis_a384336.a

section W2five

variable (h5 : ¬ {i : ℕ | A i = 5}.Infinite)
include h5

omit h5 in
theorem Ecount_le (N : ℕ) : Ecount N ≤ C N 3 := by
  unfold Ecount C
  apply card_le_card
  intro i hi
  simp only [mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.1⟩

omit h5 in
/-- `π(n) ≤ n/2 + 2` (from `π(2 + m) ≤ π 2 + φ(2)(m/2 + 1)`). -/
theorem pi_half (n : ℕ) : Nat.primeCounting n ≤ n / 2 + 2 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · have := Nat.monotone_primeCounting (show n ≤ 2 by omega)
    have h2 : Nat.primeCounting 2 = 1 := by decide
    omega
  · have := Nat.primeCounting_add_le (a := 2) (k := 2) (by norm_num) le_rfl (n - 2)
    rw [show 2 + (n - 2) = n by omega] at this
    have h2 : Nat.primeCounting 2 = 1 := by decide
    have ht : Nat.totient 2 = 1 := by decide
    rw [h2, ht] at this
    omega

omit h5 in
/-- The arithmetic core: from `64(2w² − 1)² ≤ U³` and `U ≥ 16384` (`w ≥ 2`), `32 w ≤ U`. -/
theorem w_small {w U : ℕ} (hw : 2 ≤ w) (hU : 16384 ≤ U) (h : 64 * (2 * w ^ 2 - 1) ^ 2 ≤ U ^ 3) :
    32 * w ≤ U := by
  by_contra hc
  push Not at hc
  have h1 : w ^ 2 ≤ 2 * w ^ 2 - 1 := by
    have : 1 ≤ w ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : (w ^ 2) ^ 2 ≤ (2 * w ^ 2 - 1) ^ 2 := Nat.pow_le_pow_left h1 2
  have h3 : U ^ 3 < (32 * w) ^ 3 := Nat.pow_lt_pow_left hc (by norm_num)
  have h4 : 64 * (w ^ 2) ^ 2 < (32 * w) ^ 3 := by
    calc 64 * (w ^ 2) ^ 2 ≤ 64 * (2 * w ^ 2 - 1) ^ 2 := Nat.mul_le_mul_left _ h2
      _ ≤ U ^ 3 := h
      _ < (32 * w) ^ 3 := h3
  have h5' : w * (64 * w ^ 3) < 512 * (64 * w ^ 3) := by
    have e1 : 64 * (w ^ 2) ^ 2 = w * (64 * w ^ 3) := by ring
    have e2 : (32 * w) ^ 3 = 512 * (64 * w ^ 3) := by ring
    rw [e1, e2] at h4; exact h4
  have hw512 : w < 512 := Nat.lt_of_mul_lt_mul_right h5'
  omega

/-- **The ending (note 13 §8)**: under `h5`, a bound `64 · A j ≤ U_N³` for all `j ≤ N` at all large horizons `N`
is contradictory. -/
theorem five_of_max_bound (hM : ∃ N₀, ∀ N, N₀ ≤ N → ∀ j, j ≤ N → 64 * A j ≤ C N 3 ^ 3) : False := by
  obtain ⟨K, hK⟩ := Ecount_bound_max h5
  obtain ⟨V₀, hV⟩ := V_le_sqrt_U h5
  obtain ⟨L, hL⟩ := lemma3 h5 8
  obtain ⟨N₀, hN₀⟩ := hM
  set Us := 16384 + 16 * K + 16 * V₀ + 200 with hUs
  set N := N₀ + L + 16 + sA (Us + 2) with hNdef
  set U := C N 3 with hUdef
  set V := C N 4 with hVdef
  have hUbig : Us ≤ U := by
    have h := C_three_sA (show 3 ≤ Us + 2 by omega)
    have := C_mono 3 (show sA (Us + 2) ≤ N by omega)
    omega
  set Y := U ^ 3 / 64 with hYdef
  have hY : ∀ j, j ≤ N → A j ≤ Y := by
    intro j hj
    rw [hYdef, Nat.le_div_iff_mul_le (by norm_num), mul_comm]
    exact hN₀ N (by omega) j hj
  have hY64 : 64 * Y ≤ U ^ 3 := by rw [hYdef]; exact Nat.mul_div_le _ _
  have hY16 : 16 ≤ Y := by
    rw [hYdef, Nat.le_div_iff_mul_le (by norm_num)]
    have : 11 ^ 3 ≤ U ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  set E := Ecount N with hEdef
  -- (1) the cubic count
  have hc := cubic_bound_max N Y (by omega) hY
  rw [← hUdef, ← hEdef] at hc
  have hEU : E ≤ U := Ecount_le N
  have h4E : 4 * (U - E + 2) ≤ U := by
    by_contra h
    push Not at h
    have : U ^ 3 < (4 * (U - E + 2)) ^ 3 := Nat.pow_lt_pow_left h (by norm_num)
    have e : (4 * (U - E + 2)) ^ 3 = 64 * (U - E + 2) ^ 3 := by ring
    rw [e] at this
    have := Nat.mul_le_mul_left 64 hc
    omega
  -- (2) the exceptional count
  have hE := hK N Y (by omega) hY16 hY
  rw [← hUdef, ← hVdef, ← hEdef] at hE
  have hpi := pi_half (U + V + 4)
  have hV8 : 8 * (V + 4) ≤ U := hL N (by omega)
  -- (3) the 4-count at `sA ⌊√Y⌋ + 1`
  set X := Nat.sqrt Y with hXdef
  have hX3 : 3 ≤ X := by rw [hXdef, Nat.le_sqrt]; omega
  have hX2 : X ^ 2 ≤ Y := Nat.sqrt_le' Y
  set v := C (sA X + 1) 4 with hvdef
  have hv : v ≤ U / 8 + V₀ + 7 := by
    rcases Nat.lt_or_ge v V₀ with h | h
    · omega
    · have h1 := hV (sA X + 1) h
      have h3 : C (sA X + 1) 3 ≤ X - 1 := by
        have := C_succ (sA X) 3
        have hs := sA_spec hX3
        have h32 := C_three_sA hX3
        split_ifs at this with h'
        · rw [hs.2] at h'; omega
        · omega
      rw [← hvdef] at h1
      obtain ⟨w, hw⟩ : ∃ w, w = v / 4 := ⟨_, rfl⟩
      rw [← hw] at h1
      rcases Nat.lt_or_ge w 2 with hw2 | hw2
      · omega
      · have hwX : 2 * w ^ 2 - 1 ≤ X := by omega
        have hp : (2 * w ^ 2 - 1) ^ 2 ≤ X ^ 2 := Nat.pow_le_pow_left hwX 2
        have h64 : 64 * (2 * w ^ 2 - 1) ^ 2 ≤ U ^ 3 := by
          have := Nat.mul_le_mul_left 64 (hp.trans hX2)
          omega
        have := w_small hw2 (by omega) h64
        omega
  omega

end W2five

end FactorCounting.Adjoin
