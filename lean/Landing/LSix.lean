import Landing.LSixD

/-!
# 6 occurs infinitely often in A384336 (ANS-049, refereed in ANS-046)

**`six_infinite : {i : ℕ | A i = 6}.Infinite`** for the official sequence `OMA.S_oeis_a384336.a` (0-based).

Assume 6 occurs finitely often (`h6`). At a horizon `N` put `U, V, Z, W` = the counts of 3, 4, 5, 8 and
`L = min(U, V, Z)`. Then, with `g m = 4 m (log₂ m + 4)` (the inverse of Chebyshev's bound, `le_of_primeCounting_le`):
* `U + 2 ≤ g(Z + Q)` (`Z_ge`), `min(U, Z) ≤ g(V + 3)` (`clock_UZ`), `V, Z ≤ g(U + 3)` (`clock_V`, `clock_Z`),
  `W ≤ 1 + g(c + V)` (`C8_le`), `L ≤ g(π(L) + 1)`, and `(π(L) − P)(π(L) − P − 1) ≤ 2(U + V + Z + W)` (`pairs_le`);
* `six_end` turns these into a bound `U < U₀`, which fails for large `N` because 3 recurs.
-/

namespace FactorCounting.Six

open Finset FactorCounting.Adjoin

local notation3 "A" => OMA.S_oeis_a384336.a

theorem le_g {y m : ℕ} (hm : 1 ≤ m) (h : Nat.primeCounting y ≤ m) : y ≤ g m := by
  unfold g; exact FactorCounting.Num.le_of_primeCounting_le y m hm h

theorem pi_le_filter (X P : ℕ) :
    Nat.primeCounting X ≤ ((Nat.primesLE X).filter (fun p => P ≤ p)).card + P := by
  classical
  rw [← Nat.primesLE_card_eq_primeCounting]
  have := card_filter_add_card_filter_not (s := Nat.primesLE X) (fun p => P ≤ p)
  have h2 : ((Nat.primesLE X).filter (fun p => ¬ P ≤ p)).card ≤ P := by
    have : (Nat.primesLE X).filter (fun p => ¬ P ≤ p) ⊆ range P := by
      intro q hq; simp only [mem_filter] at hq; exact mem_range.mpr (by omega)
    exact (card_le_card this).trans (by simp)
  omega

theorem two_choose (B : ℕ) : B * (B - 1) = 2 * B.choose 2 := by
  rw [Nat.choose_two_right]
  have : 2 ∣ B * (B - 1) := by
    rcases Nat.even_or_odd B with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact ⟨k * (B - 1), by rw [hk]; ring⟩
    · exact ⟨B * k, by rw [hk]; simp; ring⟩
  omega

end FactorCounting.Six

namespace FactorCounting

local notation3 "A" => OMA.S_oeis_a384336.a

open FactorCounting.Adjoin FactorCounting.Six

/-- **6 occurs infinitely often in A384336** (the official sequence `OMA.S_oeis_a384336.a`, 0-based). -/
theorem six_infinite : {i : ℕ | A i = 6}.Infinite := by
  by_contra h6
  obtain ⟨P, hP⟩ := pairs_le h6
  obtain ⟨Q, hQ⟩ := Z_ge h6
  obtain ⟨c, hc⟩ := C8_le h6
  obtain ⟨U₀, hU₀⟩ := six_end P (Q + 1) c
  -- a horizon with many 3s
  have hsA := C_three_sA (show 3 ≤ U₀ + 3 by omega)
  set N := sA (U₀ + 3) + 4 with hN
  have hU : U₀ + 1 ≤ C N 3 := by have := C_mono 3 (show sA (U₀ + 3) ≤ N by omega); omega
  have hq := hQ N
  have hp := hP N
  have hc8 := hc N (by omega)
  have hUZ := clock_UZ N
  have hV := clock_V N
  have hZ := clock_Z N
  set U := C N 3
  set V := C N 4
  set Z := C N 5
  set W := C N 8
  set L := min U (min V Z) with hL
  set m := Nat.primeCounting L with hm
  have h1 : U + 2 ≤ g (Z + (Q + 1)) := le_g (by omega) (by omega)
  have h2 : min U Z ≤ g (V + 3) := le_g (by omega) hUZ
  have h3 : V ≤ g (U + 3) := le_g (by omega) hV
  have h4 : Z ≤ g (U + 3) := le_g (by omega) hZ
  have h5 : W ≤ 1 + g (c + V) := hc8
  have h6' : L ≤ g (m + 1) := le_g (by omega) (by omega)
  have h7 : (m - P) * (m - P - 1) ≤ 2 * (U + V + Z + W) := by
    set B := ((Nat.primesLE L).filter (fun p => P ≤ p)).card with hB
    have hmB : m - P ≤ B := by have := pi_le_filter L P; omega
    have := two_choose B
    calc (m - P) * (m - P - 1) ≤ B * (B - 1) := Nat.mul_le_mul hmB (by omega)
      _ = 2 * B.choose 2 := this
      _ ≤ 2 * (U + V + Z + W) := Nat.mul_le_mul_left 2 hp
  have := hU₀ U V Z W m h1 h2 h3 h4 h5 h6' h7
  omega

end FactorCounting
