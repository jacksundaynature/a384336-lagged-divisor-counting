import Landing.PFive

/-!
# A124056: prime crossings of a divisor counter (ANS-013, Proposition 1)

For every `x` and `N`, writing `A_N(x) = D N x = #{j ≤ N : F j ∣ x}`:

    π(A_N(x)) ≤ #{j ≤ N : F j ∣ x, F j ≠ x} + D_{N+2}(3).

Each prime `p ≤ A_N(x)` is reached by the counter at a unique time `t` with `F t ∣ x`. Either `F t` is a proper
divisor of `x`, or `F t = x` and then `F (t+1) = p`, so `p` has occurred by time `N + 1` and its first occurrence is
followed by 3. No hypothesis (no `W_r`, no saturation) is needed.
-/

namespace FactorCounting.Parent

open FactorCounting

/-- The first occurrence of a prime is followed by 3. -/
theorem first_prime_three {p f : ℕ} (hp : p.Prime) (hf : F f = p) (hfirst : ∀ j < f, F j ≠ p) :
    F (f + 1) = 3 := by
  rcases (show p = 2 ∨ 3 ≤ p by have := hp.two_le; omega) with rfl | hp3
  · have hf2 : f = 2 := by
      by_contra hne
      rcases (show f < 2 ∨ 2 < f by omega) with h | h
      · interval_cases f <;> simp [F_zero, F_one] at hf
      · exact hfirst 2 h F_two
    subst hf2; decide
  · have hs := prime_succ hp hf (by have := F_le f; omega)
    rw [occ_first hf hfirst] at hs
    exact hs

/-- **ANS-013, Proposition 1.** -/
theorem prime_crossing (x N : ℕ) :
    Nat.primeCounting (D N x) ≤
      ((Finset.range (N + 1)).filter (fun j => F j ∣ x ∧ F j ≠ x)).card + occ (N + 2) 3 := by
  classical
  have hπ : Nat.primeCounting (D N x) = ((Finset.range (D N x + 1)).filter Nat.Prime).card := by
    rw [Nat.primeCounting, ← Nat.primesBelow_card_eq_primeCounting', Nat.primesBelow]
  rw [hπ]
  set S := (Finset.range (D N x + 1)).filter Nat.Prime
  have hD0 : D 0 x = 1 := by
    unfold D
    rw [show (Finset.range (0 + 1)).filter (fun j => F j ∣ x) = {0} by
      ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨h, -⟩; omega
      · rintro rfl; exact ⟨by omega, by rw [F_zero]; exact one_dvd x⟩]
    rfl
  have hex : ∀ p ∈ S, ∃ t, 0 < t ∧ t ≤ N ∧ F t ∣ x ∧ D t x = p := by
    intro p hp
    have hp' : p < D N x + 1 ∧ p.Prime := by simpa [S] using hp
    exact D_hit (Nat.zero_le N) (by rw [hD0]; exact hp'.2.one_lt) (by omega)
  choose! τ hτ using hex
  set S1 := S.filter (fun p => F (τ p) ≠ x)
  set S2 := S.filter (fun p => F (τ p) = x)
  have hfirst : ∀ p ∈ S2, ∃ f, F f = p ∧ ∀ j < f, F j ≠ p := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hpp : p.Prime := (Finset.mem_filter.mp hp').2
    exact first_occ (by have := hpp.two_le; omega)
  choose! φ hφ using hfirst
  have h1 : S1.card ≤ ((Finset.range (N + 1)).filter (fun j => F j ∣ x ∧ F j ≠ x)).card := by
    apply Finset.card_le_card_of_injOn τ
    · intro p hp
      obtain ⟨hpS, hne⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hN, hd, -⟩ := hτ p hpS
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, hd, hne⟩
    · intro p hp q hq hpq
      rw [← (hτ p (Finset.mem_filter.mp hp).1).2.2.2, ← (hτ q (Finset.mem_filter.mp hq).1).2.2.2]
      rw [show τ p = τ q from hpq]
  have h2 : S2.card ≤ occ (N + 2) 3 := by
    change S2.card ≤ ((Finset.range (N + 2 + 1)).filter (fun j => F j = 3)).card
    apply Finset.card_le_card_of_injOn (fun p => φ p + 1)
    · intro p hp
      obtain ⟨hpS, heq⟩ := Finset.mem_filter.mp hp
      obtain ⟨-, hN, -, hD⟩ := hτ p hpS
      have hpp : p.Prime := (Finset.mem_filter.mp hpS).2
      obtain ⟨hf, hfm⟩ := hφ p hp
      have hout : F (τ p + 1) = p := by rw [F_succ, heq, hD]
      have hle : φ p ≤ τ p + 1 := by
        by_contra hlt; push Not at hlt; exact hfm (τ p + 1) hlt hout
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, first_prime_three hpp hf hfm⟩
    · intro p hp q hq hpq
      have e : φ p = φ q := Nat.add_right_cancel hpq
      rw [← (hφ p hp).1, ← (hφ q hq).1, e]
  have hsplit : S.card = S1.card + S2.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (fun p => F (τ p) = x) |>.symm)]
    congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, S1, S2]
    tauto
  omega

end FactorCounting.Parent
