import Mathlib

/-!
# The corrected freeze identities (F) and (F2) for the lagged family D_δ

notes/02_model.md Lemma M3, as corrected after the independent referee report reviews/ANS-001 (§3).

`a : ℕ → ℕ` is any sequence satisfying the D_δ recurrence from index `r` on:
`a (n+1) = K a (n-δ) (a n)` for `n ≥ r`, where `K a m x = #{j ≤ m : a j ∣ x}`. The seed `a 0, …, a r` is
arbitrary.

* `freeze_F`: if `t₁ ≤ t` are visits of `v` (`t₁ ≥ r`, `t₁ ≥ δ`) and no index in `(t₁-δ, t-δ]` carries a proper
  divisor of `v`, then `a (t+1) = a (t₁+1) + #{s ∈ (t₁-δ, t-δ] : a s = v}`.
* `freeze_F2` (δ = 2): `a (t+1) + [a (t-1) = v] = a (t₁+1) + #{s ∈ [t₁, t) : a s = v} + [a (t₁-1) = v]`.
  If `t₁ = t_1 < … < t_i = t` are all the visits of `v` in `[t₁, t]`, this is (F2):
  `y_i = y_1 + (i-1) + e_1 - e_i`, with `e_1 = [a(t_1 - 1) = v]` and `e_i = [t_{i-1} = t_i - 1]`.
-/

namespace FactorCounting.Lag2

open Finset

/-- `K a m x = #{j ≤ m : a j ∣ x}`. -/
def K (a : ℕ → ℕ) (m x : ℕ) : ℕ := ((range (m + 1)).filter (fun j => a j ∣ x)).card

lemma card_Ico_split (p : ℕ → Prop) [DecidablePred p] {a b c : ℕ} (h1 : a ≤ b) (h2 : b ≤ c) :
    ((Ico a c).filter p).card = ((Ico a b).filter p).card + ((Ico b c).filter p).card := by
  rw [← Finset.Ico_union_Ico_eq_Ico h1 h2, Finset.filter_union,
    Finset.card_union_of_disjoint
      (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive a b c))]

lemma card_Ico_single (p : ℕ → Prop) [DecidablePred p] (b : ℕ) :
    ((Ico b (b + 1)).filter p).card = if p b then 1 else 0 := by
  rw [Nat.Ico_succ_singleton]
  by_cases h : p b <;> simp [Finset.filter_singleton, h]

lemma K_eq (a : ℕ → ℕ) (m x : ℕ) : K a m x = ((Ico 0 (m + 1)).filter (fun j => a j ∣ x)).card := by
  unfold K; rw [Finset.range_eq_Ico]

/-- Corrected freeze identity (F), any lag δ. -/
theorem freeze_F (a : ℕ → ℕ) {r δ v t₁ t : ℕ}
    (hrec : ∀ n, r ≤ n → δ ≤ n → a (n + 1) = K a (n - δ) (a n))
    (hr : r ≤ t₁) (hδ : δ ≤ t₁) (hle : t₁ ≤ t) (hv1 : a t₁ = v) (hv : a t = v)
    (hfree : ∀ s, t₁ - δ < s → s ≤ t - δ → a s ∣ v → a s = v) :
    a (t + 1) = a (t₁ + 1) + ((Ico (t₁ - δ + 1) (t - δ + 1)).filter (fun s => a s = v)).card := by
  rw [hrec t (by omega) (by omega), hv, hrec t₁ hr hδ, hv1, K_eq, K_eq,
    card_Ico_split _ (Nat.zero_le (t₁ - δ + 1)) (show t₁ - δ + 1 ≤ t - δ + 1 by omega)]
  congr 2
  ext s
  simp only [mem_filter, mem_Ico]
  constructor
  · rintro ⟨h, hd⟩; exact ⟨h, hfree s (by omega) (by omega) hd⟩
  · rintro ⟨h, he⟩; exact ⟨h, he ▸ dvd_rfl⟩

/-- Corrected freeze identity (F2), lag 2, with the left-boundary term `[a (t₁-1) = v]`. -/
theorem freeze_F2 (a : ℕ → ℕ) {r v t₁ t : ℕ}
    (hrec : ∀ n, r ≤ n → 2 ≤ n → a (n + 1) = K a (n - 2) (a n))
    (hr : r ≤ t₁) (h2 : 2 ≤ t₁) (hle : t₁ ≤ t) (hv1 : a t₁ = v) (hv : a t = v)
    (hfree : ∀ s, t₁ - 2 < s → s ≤ t - 2 → a s ∣ v → a s = v) :
    a (t + 1) + (if a (t - 1) = v then 1 else 0) =
      a (t₁ + 1) + ((Ico t₁ t).filter (fun s => a s = v)).card +
        (if a (t₁ - 1) = v then 1 else 0) := by
  have hF := freeze_F a hrec hr h2 hle hv1 hv hfree
  rw [show t₁ - 2 + 1 = t₁ - 1 by omega, show t - 2 + 1 = t - 1 by omega] at hF
  have s2 := card_Ico_split (fun s => a s = v) (show t₁ - 1 ≤ t - 1 by omega) (show t - 1 ≤ t by omega)
  have s3 := card_Ico_split (fun s => a s = v) (show t₁ - 1 ≤ t₁ by omega) hle
  have e1 := card_Ico_single (fun s => a s = v) (t - 1)
  have e2 := card_Ico_single (fun s => a s = v) (t₁ - 1)
  rw [show t - 1 + 1 = t by omega] at e1
  rw [show t₁ - 1 + 1 = t₁ by omega] at e2
  omega

end FactorCounting.Lag2
