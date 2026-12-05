import Landing.LClassFinal

/-!
# Theorem L(a), lag 1, part (ii): every sufficiently large integer occurs

notes/03_theorem.md §2, rows 1.1(e) and 1.2, in class form, for every divisor map `g`.

Let `s` be the least class visited infinitely often (it exists by `theoremL1`). Every class `d < s` is visited
only finitely often, so after some time `T` the only class dividing `s` that is still visited is `s` itself.
At a visit `t ≥ 1` of `s` the successor is `Dg t s - 1` (`c_succ`). After `T` the counter `Dg · s` moves only
at visits of `s`, by unit steps, and is unbounded. So the visits of `s` after `T` output every integer
`≥ Dg (T+1) s - 1`, with no gaps.

* `emitter_outputs`: some recurring class `s` and a bound `M` such that every `m ≥ M` is the successor of a
  visit of `s`.
* `theoremL2`: every sufficiently large integer occurs in `c g`.
-/

namespace FactorCounting.Lag

variable {g : ℕ → ℕ}

/-- The least recurring class outputs every large integer (an emitter). -/
theorem emitter_outputs (hg : DivMap g) :
    ∃ s M, (∀ N, ∃ n > N, g (c g n) = s) ∧
      ∀ m, M ≤ m → ∃ n, 1 ≤ n ∧ g (c g n) = s ∧ c g (n + 1) = m := by
  classical
  have hex : ∃ s, ∀ N, ∃ n > N, g (c g n) = s := theoremL1 g hg
  set s := Nat.find hex with hsdef
  have hs : ∀ N, ∃ n > N, g (c g n) = s := Nat.find_spec hex
  have hmin : ∀ d < s, ¬ ∀ N, ∃ n > N, g (c g n) = d := fun d hd => Nat.find_min hex hd
  have hs1 : 1 ≤ s := by
    obtain ⟨n, -, hn⟩ := hs 0
    have := cl_pos hg n
    omega
  have avoid : ∀ b, b ≤ s → ∃ T, ∀ d < b, ∀ n > T, g (c g n) ≠ d := by
    intro b hb
    induction b with
    | zero => exact ⟨0, fun d hd => absurd hd (Nat.not_lt_zero _)⟩
    | succ b ih =>
      obtain ⟨T, hT⟩ := ih (by omega)
      have hnb := hmin b (by omega)
      push Not at hnb
      obtain ⟨N, hN⟩ := hnb
      refine ⟨max T N, fun d hd n hn => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hd with h | h
      · exact hT d h n (by omega)
      · subst h; exact hN n (by omega)
  obtain ⟨T, hT⟩ := avoid s le_rfl
  have hunb : ∀ k, ∃ N, k ≤ Dg g N s := by
    intro k
    induction k with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨n, hn, hns⟩ := hs N
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      refine ⟨m + 1, ?_⟩
      rw [Dg_succ, if_pos (hns ▸ dvd_rfl)]
      have := Dg_mono (g := g) s (show N ≤ m by omega)
      omega
  refine ⟨s, Dg g (T + 1) s, hs, fun m hm => ?_⟩
  obtain ⟨N, hN⟩ := hunb (m + 1)
  have hTN : T + 1 ≤ N := by
    by_contra h
    have := Dg_mono (g := g) s (show N ≤ T + 1 by omega)
    omega
  obtain ⟨t, ht1, ht2, htd, htv⟩ := gen_counter_hit_exists hTN (show Dg g (T + 1) s < m + 1 by omega) hN
  have hpos := cl_pos hg t
  have hts : g (c g t) = s := by
    by_contra hne
    have hle : g (c g t) ≤ s := Nat.le_of_dvd (by omega) htd
    exact hT _ (lt_of_le_of_ne hle hne) t (by omega) rfl
  refine ⟨t, by omega, hts, ?_⟩
  rw [c_succ (by omega), hts, htv]
  omega

/-- **Theorem L(a)(ii), lag 1**: every sufficiently large integer occurs. -/
theorem theoremL2 (hg : DivMap g) : ∃ M, ∀ m, M ≤ m → ∃ n, c g n = m := by
  obtain ⟨s, M, -, h⟩ := emitter_outputs hg
  exact ⟨M, fun m hm => by obtain ⟨n, -, -, hn⟩ := h m hm; exact ⟨n + 1, hn⟩⟩

end FactorCounting.Lag
