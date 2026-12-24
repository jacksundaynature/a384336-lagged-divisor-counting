import R1H2R2
import Landing.LA384336

open OMA.S_oeis_a384336

/-- 3, 4, 5, 6 and 7 occur infinitely often in OEIS A384336: `through_seven` of pull request
lefttosolve2/open-math-agents#281431 (@Valdemar1703), with its hypothesis `R1.H1` supplied by
`FactorCounting.Lag.a384336_H1`. -/
theorem a384336_three_to_seven_infinite :
    ∀ d, 3 ≤ d → d ≤ 7 → {i : ℕ | a i = d}.Infinite :=
  DividendVisits.through_seven FactorCounting.Lag.a384336_H1

#print axioms a384336_three_to_seven_infinite
#print axioms FactorCounting.Lag.a384336_H1
