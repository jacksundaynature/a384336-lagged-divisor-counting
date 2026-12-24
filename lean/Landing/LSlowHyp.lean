import Landing.LSevenBase
import Landing.LCross

/-!
# The hypotheses of the slow-fourth-emitter theorem (A384336, 0-based)

`SlowFourth e`: `e ≥ 6` is an emitter whose output is `C t e + b` from some time on, large primes have at most four
visits, 11 is finite, the first visit of `2q` comes before the first visit of `q`, and one of 3, 4, 5 delivers `2q`
at a time when `q` has four visits.
-/

namespace FactorCounting.Slow

open Finset FactorCounting.Adjoin FactorCounting.Lag FactorCounting.Seven

local notation3 "A" => OMA.S_oeis_a384336.a

/-- From some time on, the output at a visit of `v` is the count of `v` plus a constant. -/
def Clocked (v : ℕ) : Prop := ∃ b T, ∀ t, T ≤ t → A t = v → A (t + 1) = C t v + b

structure SlowFourth (e : ℕ) : Prop where
  six_le : 6 ≤ e
  emits : Emits e
  clocked : Clocked e
  four : ∃ P, ∀ p, p.Prime → P ≤ p → ∀ n, C n p ≤ 4
  no_eleven : {i : ℕ | A i = 11}.Finite
  first : ∃ Q, ∀ q, q.Prime → Q ≤ q → ∀ t, A t = q * 2 → C t (q * 2) = 1 → C t q = 0
  late : ∃ Q, ∀ q, q.Prime → Q ≤ q →
    ∃ d ∈ ({3, 4, 5} : Finset ℕ), ∃ t, A t = d ∧ A (t + 1) = q * 2 ∧ 4 ≤ C (t + 1) q

/-- A value whose proper divisors `≥ 3` are finite is clocked. -/
theorem clocked_of {v : ℕ} (hv3 : 3 ≤ v)
    (hmin : ∀ d, d ∣ v → 3 ≤ d → d ≠ v → {i : ℕ | A i = d}.Finite) : Clocked v := by
  classical
  obtain ⟨T₀, hT₀⟩ := cutoff_of (B := v.divisors.filter (fun d => 3 ≤ d ∧ d ≠ v)) (fun d hd => by
    simp only [mem_filter, Nat.mem_divisors] at hd
    exact hmin d hd.1.1 hd.2.1 hd.2.2)
  set T := T₀ + 6 with hT
  have hno : ∀ t, T ≤ t → ¬ (A t ∣ v ∧ A t ≠ v) := fun t ht h => by
    refine hT₀ t (by omega) ?_
    have h3 : 3 ≤ A t := A_ge_three (by omega)
    simp only [coe_filter, Set.mem_ofPred_eq, Nat.mem_divisors]
    exact ⟨⟨h.1, by omega⟩, h3, h.2⟩
  set P : ℕ → ℕ := fun t => ((range (t + 1)).filter (fun s => A s ∣ v ∧ A s ≠ v)).card with hP
  have hconst : ∀ t, T ≤ t → P t = P T := fun t ht => by
    simp only [hP]
    congr 1
    ext s
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      by_contra hs
      exact hno s (by omega) h2
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h2⟩
  have hpos : 1 ≤ P T := by
    refine card_pos.mpr ⟨0, ?_⟩
    have h0 : A 0 = 1 := by decide
    simp only [mem_filter, mem_range]
    exact ⟨by omega, by rw [h0]; exact one_dvd _, by rw [h0]; omega⟩
  refine ⟨P T - 1, T, fun t ht htv => ?_⟩
  have h1 := Return.succ_F t (by omega)
  rw [htv] at h1
  have h2 := Cross.F_split t v
  have h3 := hconst t ht
  simp only [hP] at h3 hpos ⊢
  omega

end FactorCounting.Slow
